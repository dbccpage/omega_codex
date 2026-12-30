import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.LatticeLength
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.BoundedGrowth
import Gln.GaussianModel.SteinbergForms.Deformation.ColengthCost.Corank

noncomputable section
namespace SteinbergForms.Length
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Matrix
open SteinbergForms.Deform (IsInt)
open Fintype (card)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {σ : Scale} {ι I J : Type} [Finite ι] [Fintype I] [Fintype J] {η θ : ℝ}

section
variable {V n : Type} [Fintype V] [DecidableEq V]

variable (𝕜) in
def pair : (V → Cl) →ₗ[𝕜.int] (n → Cl) →ₗ[𝕜.int] V × n → Cl := .mk₂ _ (fun w g p => w p.1 * g p.2) (fun _ _ _ => funext fun _ => add_mul ..)
  (fun c _ _ => funext fun _ => mul_assoc c.1 _ _) (fun _ _ _ => funext fun _ => mul_add ..) fun c _ _ => funext fun _ => mul_left_comm _ c.1 _

omit [Fintype V] [DecidableEq V] in
theorem pair_apply (w : V → Cl) (g : n → Cl) (p) : pair 𝕜 w g p = w p.1 * g p.2 := rfl

omit [Fintype V] [DecidableEq V] in
theorem columns_kronecker (A : Matrix V V Cl) (B : Matrix n n Cl) : 𝕜.columns (A ⊗ₖ B) = .map₂ (pair 𝕜) (𝕜.columns A) (𝕜.columns B) := by
  simp only [columns, Submodule.map₂_span_span, Set.image2_range]; rfl

omit [Finite ι] in
theorem ordLen_flag (Λ : (ι →₀ ℕ) → Matrix V V Cl) (one : Λ 0 = 1) (mul : ∀ d e, Λ d * Λ e = Λ (d + e)) (fin : {d | Λ d ≠ 0}.Finite)
    (int : ∀ d, ∀ w ∈ 𝕜.cube V 1, Λ d *ᵥ w ∈ 𝕜.cube V 1) {G N : Submodule 𝕜.int (n → Cl)} {T}
    (f : FiniteMod (.map₂ (pair 𝕜) (𝕜.cube V 1) G) T) (f' : FiniteMod G N)
    (h : ∀ w ∈ 𝕜.cube V 1, ∀ W ≤ 𝕜.cube V 1, (∀ d ≠ 0, Λ d *ᵥ w ∈ W) → N ≤ (Submodule.map₂ (pair 𝕜) W G ⊔ T).comap (pair 𝕜 w)) :
    ordLen (.map₂ (pair 𝕜) (𝕜.cube V 1) G) T ≤ card V * ordLen G N := by
  suffices ∀ r : ℕ, ∀ W ≤ 𝕜.cube V 1, (∀ d, ∀ w ∈ W, Λ d *ᵥ w ∈ W) → Module.finrank Cl (Submodule.span Cl (W : Set (V → Cl))) = r →
      ordLen (.map₂ (pair 𝕜) W G) T ≤ r * ordLen G N from
    (this _ _ le_rfl int rfl).trans (mul_le_mul_of_nonneg_right (mod_cast (Submodule.finrank_le _).trans (by simp)) (ordLen_nonneg ..))
  intro r
  induction r using Nat.strong_induction_on with | _ r ih => ?_
  rintro W le st rfl
  have pos := ordLen_nonneg G N
  obtain rfl | ne := eq_or_ne W ⊥
  · rw [ordLen_of_le (by simp)]; positivity
  obtain ⟨x, mx, nx⟩ := W.ne_bot_iff.1 ne
  obtain ⟨u, nu⟩ := Function.ne_iff.1 nx
  obtain ⟨d, ⟨x, mx, nx⟩, top⟩ := Set.exists_max_image {d | ∃ w ∈ W, (Λ d *ᵥ w) u ≠ 0} (·.degree) (fin.subset fun d ⟨_, _, n⟩ e => by simp [e] at n) ⟨0, x, mx, by simpa [one]⟩
  let φ : (V → Cl) →ₗ[Cl] Cl := .proj u ∘ₗ (Λ d).mulVecLin
  let W' := W ⊓ φ.ker.restrictScalars 𝕜.int
  have low {e w} (n : e ≠ 0) (m : w ∈ W) : Λ e *ᵥ w ∈ W' := ⟨st e w m, by_contra fun k => by
    simpa [Finsupp.degree_eq_zero_iff, n] using top (d + e) ⟨w, m, by rwa [← mul, ← mulVec_mulVec]⟩⟩
  obtain ⟨c, ec⟩ := (IsPrincipalIdealRing.principal ((W.map (φ.restrictScalars 𝕜.int)).comap (Algebra.linearMap _ Cl))).1
  obtain ⟨w, mw, ew : φ w = c⟩ := ec.ge (Submodule.mem_span_singleton_self c)
  have gen : Submodule.map₂ (pair 𝕜) W G ≤ G.map (pair 𝕜 w) ⊔ .map₂ (pair 𝕜) W' G := Submodule.map₂_le.2 fun y my g mg => by
    obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 ((SetLike.ext_iff.1 ec ⟨φ y, (le (st d y my) u).imp_right (·.trans norm_one.le)⟩).1 ⟨y, my, rfl⟩)
    exact Submodule.mem_sup.2 ⟨_, ⟨a • g, G.smul_mem a mg, rfl⟩, _, Submodule.apply_mem_map₂ _ (m := y - a • w) ⟨sub_mem my (W.smul_mem a mw),
      show φ _ = 0 by rw [map_sub, φ.map_smul_of_tower, ew]; exact sub_eq_zero.2 congr(($e).1).symm⟩ mg, by simp⟩
  have lt := Submodule.finrank_lt_finrank_of_lt ((Submodule.span_mono (R := Cl) (s := (W' : Set (V → Cl))) (t := W) fun _ m => m.1).lt_of_not_ge fun l =>
    nx ((Submodule.span_le (p := φ.ker)).2 (fun _ m => m.2) (l (Submodule.subset_span mx))))
  have ih := ih _ lt W' (inf_le_left.trans le) (fun e y m => (eq_or_ne e 0).elim (fun k => by rwa [k, one, one_mulVec]) (low · m.1)) rfl
  have sub : Submodule.map₂ (pair 𝕜) W' G ≤ .map₂ (pair 𝕜) W G := Submodule.map₂_le_map₂_left inf_le_left
  have add := ordLen_add le_sup_right (sup_le_sup_right sub T) (by
    simpa [FiniteMod, Submodule.sup_toAddSubgroup] using f.mono_left (Submodule.map₂_le_map₂_left le))
  rw [ordLen_sup _ T, ordLen_sup _ T] at add
  grw [← add, gen.antisymm (sup_le (Submodule.map_le_iff_le_comap.2 fun _ => Submodule.apply_mem_map₂ _ mw) sub), sup_assoc, ordLen_sup, ordLen_map, ih,
    ordLen_mono le_rfl (h w (le mw) W' (inf_le_left.trans le) fun _ n => low n mw) f', ← Nat.add_one_le_of_lt lt]
  push_cast; linarith

end

variable {V n : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

variable (K) in
def cols (T : Chart n) (a : J → ∀ i, Matrix (n i) (n i) Cl) : K.Mod Unit := Finset.univ.sup fun j => (ordOp K T (a j)).lattice

omit [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem le_cols (T : Chart n) (a : J → ∀ i, Matrix (n i) (n i) Cl) (j) : (ordOp K T (a j)).lattice ≤ cols K T a :=
  Finset.le_sup (f := fun j => (ordOp K T (a j)).lattice) (Finset.mem_univ j)

theorem ordLat_iSup (T : Chart n) {a : J → ∀ i, Matrix (n i) (n i) Cl} (o : ∀ j, OrdOver 𝕜 (a j)) :
    (IsOrdLat fun i => ⨆ j, 𝕜.columns (a j i)) ∧ (ordLat K T fun i => ⨆ j, 𝕜.columns (a j i)) = cols K T a := by
  simp only [cols, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset J) using Finset.cons_induction with
  | empty =>
    have o : OrdOver 𝕜 fun i => (0 : Matrix (n i) (n i) Cl) := .of_int (.of_forall fun _ => .zero)
    exact ⟨by simpa using isOrdLat_columns.2 o, (ordLat_eq_lattice T o (by simp)).trans (by simp)⟩
  | cons j s _ h =>
    have k := isOrdLat_columns.2 (o j)
    simp only [Finset.sup_cons]; exact ⟨k.sup h.1, by rw [ordLat_sup T k h.1, h.2, ordLat_eq_lattice T (o j) (by simp)]⟩

theorem tendsto_ordLen {T : Chart n} (one : ordOp K T (fun _ => 1) = 1) {g} {a : J → ∀ i, Matrix (n i) (n i) Cl} {b : I → ∀ i, Matrix (n i) (n i) Cl} (og : OrdOver 𝕜 g)
    (oa : ∀ j, OrdOver 𝕜 (a j)) (ob : ∀ j, OrdOver 𝕜 (b j)) (θ) : let N (i) := (𝕜.cube _ (ellPow θ i) ⊔ ⨆ j, 𝕜.columns (a j i)) ⊔ ⨆ j, 𝕜.columns (b j i)
    (∀ᶠ i in σ.𝒰, FiniteMod (𝕜.columns (g i)) (N i)) ∧
      Tendsto (fun i => ordLen (𝕜.columns (g i)) (N i) / (σ.N i * card (n i))) σ.𝒰 (𝓝 (len (ordOp K T g).lattice (ball θ ⊔ cols K T a ⊔ cols K T b))) := by
  obtain ⟨⟨la, ea⟩, lb, eb⟩ := And.intro (ordLat_iSup (K := K) T oa) (ordLat_iSup (K := K) T ob)
  have lc : IsOrdLat fun i => 𝕜.cube (n i) (ellPow θ i) := isOrdLat_cube
  have lg := isOrdLat_columns.2 og
  have d := ((isFull_cube (c := ellPow θ) fun _ => zpow_ne_zero _ l_ne).mono (.of_forall fun _ => le_sup_of_le_left le_sup_left)).discreteMod lg ((lc.sup la).sup lb)
  have t := tendsto_len_ordLat (K := K) T lg ((lc.sup la).sup lb) d
  rw [ordLat_sup T (lc.sup la) lb, ordLat_sup T lc la, ea, eb, ordLat_cube T one (c := ellPow θ) (fun _ => zpow_mem (natCast_mem ..) _) (norm_scalarOp_ellPow θ),
    ordLat_eq_lattice T og (by simp), one] at t
  exact ⟨d.finite lg, by simpa only [Bop.rank_one, one_mul] using t⟩

def Thin.mat (Λ : Thin ι η V) (A : ∀ i, Matrix (n i) (n i) (MvPowerSeries ι Cl)) (i : σ) : Matrix (V i × n i) (V i × n i) Cl := of fun p q => Λ.act i (A i p.2 q.2) p.1 q.1

def Coefs (η : ℝ) (A : ∀ i, Matrix (n i) (n i) (MvPowerSeries ι Cl)) (g : ∀ i, Matrix (n i) (n i) Cl) (r : J → ∀ i, Matrix (n i) (n i) Cl) : Prop :=
  ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ i in σ.𝒰, ∀ d : ι →₀ ℕ, d.degree < η * σ.N i → 𝕜.columns ((A i).map (·.coeff d)) ≤ 𝕜.columns (g i) ⊔ ⨆ j, 𝕜.columns (r j i)

variable {A B : ∀ i, Matrix (n i) (n i) (MvPowerSeries ι Cl)} {g : ∀ i, Matrix (n i) (n i) Cl} {r : J → ∀ i, Matrix (n i) (n i) Cl}

theorem Coefs.of_field (h : ∀ᶠ i in σ.𝒰, ∀ d : ι →₀ ℕ, d.degree < η * σ.N i → 𝕜.columns ((A i).map (·.coeff d)) ≤ 𝕜.columns (g i) ⊔ ⨆ j, 𝕜.columns (r j i)) : Coefs η A g r :=
  (eventually_ge_atTop 𝕜).mono fun 𝕜' le => h.mono fun i h d l => by
    have h := h d l
    simp only [columns, ← Submodule.span_iUnion, ← Submodule.span_union, Submodule.span_le] at h ⊢
    exact fun _ m => Submodule.span_induction (fun _ m => Submodule.subset_span m) (zero_mem _) (fun _ _ _ _ => add_mem)
      (fun c _ _ => Submodule.smul_mem _ (⟨c, le c.2.1, c.2.2⟩ : 𝕜'.int)) (h m)

theorem Coefs.of_int (h : ∀ᶠ i in σ.𝒰, ∀ d, Entries 𝕜.int ((A i).map (·.coeff d))) : Coefs η A (fun _ => 1) r :=
  .of_field (𝕜 := 𝕜) (h.mono fun i h d _ => le_sup_of_le_left (columns_le_columns.2 ⟨_, h d, one_mul _⟩))

namespace Thin
variable (Λ : Thin ι η V)

theorem mat_mul (A B : ∀ i, Matrix (n i) (n i) (MvPowerSeries ι Cl)) : Λ.mat (fun i => A i * B i) = fun i => Λ.mat A i * Λ.mat B i := by
  ext; simp [mat, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]

theorem expansion : ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ i in σ.𝒰, (∀ d, Entries 𝕜.int (Λ.act i (.monomial d 1))) ∧ ∃ s : Finset (ι →₀ ℕ), (∀ d, d ∈ s ↔ d.degree < η * σ.N i) ∧
    ∀ F, Λ.act i F = ∑ d ∈ s, F.coeff d • Λ.act i (.monomial d 1) := by
  classical
  filter_upwards [Λ.bound] with 𝕜 b
  filter_upwards [b, Λ.null] with i b null
  obtain ⟨s, e⟩ := ((Finsupp.finite_of_degree_le (σ := ι) ⌊η * σ.N i⌋₊).subset (t := {d | d.degree < η * σ.N i}) fun _ l => Nat.le_floor (le_of_lt l)).exists_finset
  refine ⟨fun d => b 1 _ (.monomial .one d), s, e, fun F => ?_⟩
  have e := null (F - ∑ d ∈ s, F.coeff d • .monomial d 1) fun d l => by simp [MvPowerSeries.coeff_monomial, (e d).2 l]
  simpa only [map_sub, sub_eq_zero, map_sum, map_smul] using e

variable {Λ} in
theorem mat_eq {i} {s : Finset (ι →₀ ℕ)} (h : ∀ F, Λ.act i F = ∑ d ∈ s, F.coeff d • Λ.act i (.monomial d 1)) :
    Λ.mat A i = ∑ d ∈ s, Λ.act i (.monomial d 1) ⊗ₖ (A i).map (·.coeff d) := by
  ext; rw [mat, of_apply, h]; simp [Matrix.sum_apply, mul_comm]

theorem columns_le (h : Coefs η A g r) : ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ i in σ.𝒰,
    𝕜.columns (Λ.mat A i) ≤ 𝕜.columns ((1 : Matrix (V i) (V i) Cl) ⊗ₖ g i) ⊔ ⨆ j, 𝕜.columns ((1 : Matrix (V i) (V i) Cl) ⊗ₖ r j i) := by
  filter_upwards [h, Λ.expansion] with 𝕜 h e
  filter_upwards [h, e] with i h ⟨int, s, m, e⟩
  simp only [columns_kronecker, ← Submodule.map₂_iSup_right, ← Submodule.map₂_sup_right]
  refine Coef.columns_le.2 fun w => ?_
  rw [mat_eq e, show ∀ f : _ → Matrix (V i × n i) (V i × n i) Cl, (∑ d ∈ s, f d).col w = ∑ d ∈ s, (f d).col w from fun f => by ext; simp [Matrix.sum_apply]]
  exact sum_mem fun d k => Submodule.map₂_le_map₂ (columns_le_columns.2 ⟨_, int d, one_mul _⟩) (h d ((m d).1 k)) ((columns_kronecker ..).le (col_mem _ w))

theorem isInt (h : Coefs η A g r) (ig : IsInt g) (ir : ∀ j, IsInt (r j)) : IsInt (Λ.mat A) := by
  have k {g : ∀ i, Matrix (n i) (n i) Cl} (h : IsInt g) := ((IsInt.one (ι := V)).kronecker h).eventually
  obtain ⟨𝕜, h, a, b⟩ := ((Λ.columns_le h).and ((k ig).and (eventually_all.2 fun j => k (ir j)))).exists
  refine ⟨𝕜, ?_⟩
  filter_upwards [h, a, eventually_all.2 b] with i h a b
  have iff (a : Matrix (V i × n i) (V i × n i) Cl) : Entries 𝕜.int a ↔ 𝕜.columns a ≤ 𝕜.cube _ 1 := by simp [columns_le_cube' (one_mem 𝕜)]
  simp only [iff] at a b ⊢; exact h.trans (sup_le a (iSup_le b))

variable {R : Chart V} {T : Chart n} (d : Disjoint R.sites T.sites) (oR : ordOp K R (fun _ => 1) = 1)
include oR

theorem _root_.SteinbergForms.Length.ordOp_right (h : Ordinary g) : (ordOp K (R.tens T d) fun i => (1 : Matrix (V i) (V i) Cl) ⊗ₖ g i) = ordOp K T g := by
  rw [ordOp_kronecker _ _ _ .one h, oR, one_mul]

theorem lattice_le (h : Coefs η A g r) (ig : IsInt g) (ir : ∀ j, IsInt (r j)) : (ordOp K (R.tens T d) (Λ.mat A)).lattice ≤ (ordOp K T g).lattice ⊔ cols K T r := by
  obtain ⟨𝕜, h⟩ := (Λ.columns_le h).exists
  have o (j : Option J) : Ordinary (j.elim g r) := j.rec ig.ordinary fun j => (ir j).ordinary
  refine (Deform.lattice_ordOp_le (𝕜 := 𝕜) (R.tens T d) (fun j => (Ordinary.one (ι := V)).kronecker (o j)) (h.mono fun i h => by rw [iSup_option]; exact h)).trans
    (Finset.sup_le fun j _ => ?_)
  rw [ordOp_right d oR (o j)]
  obtain _ | j := j
  exacts [le_sup_left, le_sup_of_le_right (le_cols T r j)]

theorem len_le (oT : ordOp K T (fun _ => 1) = 1) (p : 0 < η) {A : I → _} (h : ∀ k, Coefs η (A k) g r) (ig : IsInt g) (ir : ∀ j, IsInt (r j)) {a : I → ∀ i, Matrix (n i) (n i) Cl}
    (oa : ∀ k, Ordinary (a k)) (e : ∀ᶠ i in σ.𝒰, ∀ k, (A k i).map (·.coeff 0) = a k i) (θ) :
    len (ordOp K T g).lattice (ball θ ⊔ cols K T r ⊔ cols K (R.tens T d) fun k => Λ.mat (A k)) ≤ len (ordOp K T g).lattice (ball θ ⊔ cols K T r ⊔ cols K T a) := by
  classical
  obtain ⟨𝕜, ex, og, or, all⟩ := (Λ.expansion.and (ig.ordinary.eventually_over.and ((eventually_all.2 fun j => (ir j).ordinary.eventually_over).and
    (eventually_all.2 fun k => (h k).and ((oa k).eventually_over.and (Λ.isInt (h k) ig ir).ordinary.eventually_over))))).exists
  obtain ⟨f, t⟩ := tendsto_ordLen oT og or (fun k => (all k).2.1) θ
  obtain ⟨f', t'⟩ := tendsto_ordLen (K := K) (T := R.tens T d) (by simpa [oT] using ordOp_right d oR .one) (OrdOver.one.kronecker og) (fun j => OrdOver.one.kronecker (or j))
    (fun k => (all k).2.2) θ
  rw [cols] at t'; simp only [ordOp_right d oR ig.ordinary, ordOp_right d oR (ir _).ordinary] at t'
  refine le_of_tendsto_of_tendsto t' t ?_
  filter_upwards [f, f', ex, e, eventually_all.2 fun k => (all k).1] with i f f' ⟨int, s, m, ex⟩ e h
  simp only [columns_kronecker, columns_one, ← Submodule.map₂_iSup_right] at f' ⊢
  grw [ordLen_flag (fun d => Λ.act i (.monomial d 1)) (map_one _) (by simp [← map_mul, MvPowerSeries.monomial_mul_monomial])
    (s.finite_toSet.subset fun d n => by_contra fun k : d ∉ s => n (by rw [ex]; simp [MvPowerSeries.coeff_monomial, k]))
    (fun d w m => by simpa [mem_cube, mem_int'] using (int d).mulVec (x := w) (by simpa [mem_cube, mem_int'] using m)) f' f fun w mw W le low => ?_]
  · rw [Fintype.card_prod, Nat.cast_mul, mul_left_comm, mul_div_mul_comm]
    exact mul_le_of_le_one_left (div_nonneg (ordLen_nonneg ..) (by positivity)) (div_self_le_one _)
  refine sup_le (sup_le (fun x k => ?_) fun x k => ?_) (iSup_le fun k => Coef.columns_le.2 fun v => ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.mem_sup_left fun u => (Below.mul (mw u.1) (k u.2)).mono (s := ‖ellPow θ i‖) (by simp)))
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.apply_mem_map₂ _ mw k)))
  have col : ∑ d ∈ s, pair 𝕜 (Λ.act i (.monomial d 1) *ᵥ w) (((A k i).map (·.coeff d)).col v) ∈ 𝕜.columns (Λ.mat (A k) i) := by
    convert sum_mem (t := .univ) fun u _ => Submodule.smul_mem _ (⟨w u, (mw u).imp_right (·.trans norm_one.le)⟩ : 𝕜.int) (col_mem (Λ.mat (A k) i) (u, v))
    ext; simp only [mat_eq ex, Finset.sum_apply, Pi.smul_apply, col_apply, Matrix.sum_apply, Finset.smul_sum]; rw [Finset.sum_comm]
    simp only [pair_apply, mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc ..).trans (mul_left_comm ..)
  rw [← s.add_sum_erase _ ((m 0).2 (by simpa [p] using σ.N_pos i)), MvPowerSeries.monomial_zero_one, map_one, one_mulVec, e] at col
  rw [Submodule.mem_comap]
  refine (Submodule.add_mem_iff_left _ (sum_mem fun d md => ?_)).1 (Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem k col)))
  obtain ⟨n, md⟩ := Finset.mem_erase.1 md
  exact ((Submodule.map₂_sup_right ..).trans_le (sup_le_sup_left (le_sup_of_le_left ((Submodule.map₂_le_map₂_left le).trans le_sup_right)) _))
    (Submodule.apply_mem_map₂ _ (low d n) (h k d ((m d).1 md) (col_mem _ v)))

end Thin
end SteinbergForms.Length
