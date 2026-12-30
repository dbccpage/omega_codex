import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.HarnackHolomorphic
import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.OperatorLengths
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section
namespace SteinbergForms.Sheets.Zeros
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Matrix Lin.Sub Stack
open SteinbergRankThree.Half (Cl Coef)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (opLength)
open SteinbergForms.Local.Lengths (tuple)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {θ d ε : ℝ}

section
variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem act_fromCols (A : Matrix α β (Bop K)) (B : Matrix α γ (Bop K)) :
    (toMap (fromCols A B)).act (ball 0) = (toMap A).act (ball 0) ⊔ (toMap B).act (ball 0) := by
  rw [Lin.Sub.sup_eq_map, ← act_prod, ball_prod, ← act_ofMat, ← act_comp]
  congr 1; ext; simp [toMap_apply]

theorem matLen_conj_le {U : Matrix γ α (Bop K)} {V : Matrix β δ (Bop K)} (h : ∀ u v, ‖U u v‖ ≤ (ℓ : ℝ) ^ d) (k : ∀ u v, ‖V u v‖ ≤ (ℓ : ℝ) ^ d) (p : 0 ≤ d)
    (M : Matrix α β (Bop K)) (θ) : matLen (U * (M * V)) θ ≤ matLen M θ + 2 * d * Nat.card α := by
  have a := matLen_mul_le_right h (M * V) (θ + d)
  have b := act_toMap_le (a := V) (t := -d) (by simpa)
  have := act_toMap_within M
  rw [add_sub_cancel_right] at a
  refine a.trans ?_
  rw [matLen, toMap_mul, act_comp]
  refine (len_mono_left ((act_mono _ b).trans (act_ball ..).le) _).trans ?_
  grw [len_twist_left _ _ _, twist_ball, len_triangle _ (ball θ) _, len_ball_ball (by linarith), matLen]
  exact le_of_eq (by ring)

variable (H : Matrix α (Unit ⊕ β) (Bop K))
def markSub : K.Sub Unit := (toMap H.toCols₁).preimage (toMap H.toCols₂).range
def markMod (θ : ℝ) : K.Mod Unit := (toMap H.toCols₁).submodulePreimage ((toMap H.toCols₂).act (ball 0) ⊔ ball θ)
def markLen (Y : K.Sub Unit) (θ : ℝ) : ℝ := len ((toMap H.toCols₁).act (lat Y) ⊔ (toMap H.toCols₂).act (ball 0)) (ball θ)

variable {H}
theorem ball_le_markMod (h : ∀ u v, ‖H u v‖ ≤ 1) (θ) : ball θ ≤ markMod H θ := act_le_iff.1 <| le_sup_of_le_right <| by
  rw [act_ball]; simpa using (twist θ).mono (act_toMap_le (a := H.toCols₁) (t := 0) (by simp [h]))

theorem act_markMod_le {u : Bop K} (n : ‖u‖ ≤ 1) (c : ∀ x y, Commute u (H x y)) : u.val.act (markMod H θ) ≤ markMod H θ := by
  classical
  have N {α : Type} [Fintype α] [DecidableEq α] : (toMap (diagonal fun _ : α => u)).act (ball 0) ≤ ball 0 := act_toMap_le fun _ _ => by
    rw [diagonal_apply]; split <;> simp [n]
  have E {γ : Type} [Fintype γ] [DecidableEq γ] (f : γ → Unit ⊕ β) (M) : (toMap (H.submatrix id f)).act ((toMap (diagonal fun _ => u)).act M) =
      (toMap (diagonal fun _ => u)).act ((toMap (H.submatrix id f)).act M) := by
    simp only [← act_comp, ← toMap_mul]; congr 2; ext : 1; simp [(c ..).eq]
  refine act_le_iff.1 (le_of_eq_of_le (Eq.trans (by rw [toMap_unit, diagonal_apply_eq]; rfl) (E .inl (markMod H θ))) ?_)
  refine (act_mono _ (act_le_iff.2 le_rfl)).trans ?_
  rw [act_sup, act_ball _ θ]
  exact sup_le_sup ((E .inr _).ge.trans (act_mono _ N)) (by simpa using (twist θ).mono (N (α := α)))
end

variable {J : Type} [Fintype J] [DecidableEq J] {α β : J → Type} [∀ j, Fintype (α j)] [∀ j, Fintype (β j)]
  {H H' : ∀ j, Matrix (α j) (Unit ⊕ β j) (Bop K)} {s s' : J → Bop K}

def big {R : Type} [Ring R] (H : ∀ j, Matrix (α j) (Unit ⊕ β j) R) (s : J → R) : Matrix (Σ j, α j) (Unit ⊕ Σ j, β j) R :=
  fromCols (.of fun u v => H u.1 u.2 (.inl v) * s u.1) (blockDiagonal' fun j => (H j).toCols₂)

omit [SteinbergRankThree.Datum] [Fintype J] [∀ j, Fintype (α j)] [∀ j, Fintype (β j)] in
theorem big_entry (u : Σ j, α j) (v : Unit ⊕ Σ j, β j) : (∀ (R : Type) [Ring R] H (s : J → R), big H s u v = 0) ∨ ∃ w,
    (∀ (R : Type) [Ring R] H (s : J → R), big H s u v = H u.1 u.2 w) ∨ ∀ (R : Type) [Ring R] H (s : J → R), big H s u v = H u.1 u.2 w * s u.1 := by
  obtain ⟨⟨j, u⟩, v | ⟨k, v⟩⟩ := u, v
  · exact .inr ⟨.inl v, .inr fun _ _ _ _ => rfl⟩
  obtain rfl | n := eq_or_ne j k
  · exact .inr ⟨.inr v, .inl (by simp [big])⟩
  · exact .inl (by simp [big, blockDiagonal'_apply_ne _ _ _ n])

omit [SteinbergRankThree.Datum] [Fintype J] [∀ j, Fintype (α j)] [∀ j, Fintype (β j)] in
theorem map_big {R R' : Type} [Ring R] [Ring R'] (φ : R →+* R') (H : ∀ j, Matrix (α j) (Unit ⊕ β j) R) (s) :
    (big H s).map φ = big (fun j => (H j).map φ) fun j => φ (s j) := by
  ext u v; obtain e | ⟨w, e | e⟩ := big_entry u v <;> simp [e]

theorem onMap_blocks {L} (φ : Hom K L) (G : ∀ j, Matrix (α j) (β j) (Bop K)) (x) :
    φ.onMap (toMap (blockDiagonal' G)) x = fun u => φ.onMap (toMap (G u.1)) (x ⟨u.1, ·⟩) u.2 := by
  ext ⟨j, u⟩
  rw [onMap_toMap_apply, Fintype.sum_sigma, Fintype.sum_eq_single j fun k n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm]]
  simp [onMap_toMap_apply]

theorem act_blocks (G : ∀ j, Matrix (α j) (β j) (Bop K)) : (toMap (blockDiagonal' G)).act (ball 0) = sigma fun j => (toMap (G j)).act (ball 0) := by
  ext y
  simp only [mem_act, mem_sigma, onMap_blocks, Classical.skolem]
  exact ⟨fun ⟨x, m, e⟩ => ⟨_, fun j => ⟨mem_ball_iff.2 fun v => mem_ball_iff.1 m ⟨j, v⟩, e ▸ rfl⟩⟩,
    fun ⟨x, h⟩ => ⟨fun v => x v.1 v.2, mem_ball_iff.2 fun v => mem_ball_iff.1 (h v.1).1 v.2, funext fun u => congrFun (h u.1).2 u.2⟩⟩

omit [DecidableEq J] in
theorem onMap_column {L} (φ : Hom K L) (x) : φ.onMap (toMap (.of fun (u : Σ j, α j) v => H u.1 u.2 (.inl v) * s u.1)) x =
    fun u => φ.onMap (toMap (H u.1).toCols₁) (φ.onMap (s u.1).val x) u.2 := by ext; simp [onMap_toMap_apply]

variable (H s) in
theorem rank_big : rk (toMap (big H s)).range = ∑ j, rk (toMap (H j).toCols₂).range + (1 - rk (inter fun j => (s j).val.preimage (markSub (H j)))) := by
  have e := congr(span $(act_fromCols (.of fun (u : Σ j, α j) v => H u.1 u.2 (.inl v) * s u.1) (blockDiagonal' fun j => (H j).toCols₂)))
  rw [act_blocks] at e
  set f := toMap (.of fun (u : Σ j, α j) v => H u.1 u.2 (.inl v) * s u.1)
  replace e : (toMap (big H s)).range = f.range ⊔ sigma fun j => (toMap (H j).toCols₂).range := by simpa [big] using e
  rw [show (inter fun j => (s j).val.preimage (markSub (H j))) = f.preimage (sigma fun j => (toMap (H j).toCols₂).range) by
    ext x; simp only [mem_inter, markSub, Lin.Map.mem_preimage, mem_sigma]; congr! 2; ext; simp [f, toMap_apply],
    Lin.Map.rk_preimage, e, ← rk_sigma]
  simp [exc]

variable (h : ∀ j u v, ‖H j u v‖ ≤ 1)
include h

omit [DecidableEq J] in
theorem ball_le_marks (θ) : ball θ ≤ .pi fun j => markMod (H j) θ := fun _ m => mem_pi.2 fun j => ball_le_markMod (h j) θ (mem_ball_iff.1 m (j, ()))

theorem matLen_big (n : ∀ j, ‖s j‖ ≤ 1) (θ) :
    matLen (big H s) θ = ∑ j, matLen (H j).toCols₂ θ + len ((tuple s).act (ball 0)) (.pi fun j => markMod (H j) θ) := by
  have b : (ball θ : K.Mod (Σ j, α j)) = sigma fun _ => ball θ := by ext; simp [ball, Sigma.forall]
  have := act_toMap_within (blockDiagonal' fun j => (H j).toCols₂)
  have := act_toMap_within (.of fun (u : Σ j, α j) v => H u.1 u.2 (.inl v) * s u.1)
  rw [matLen, big, act_fromCols, len_sup_eq _ _ _, add_comm, len_act_eq (toMap (.of _)) _ _ (by within), len_act_eq (tuple s) _ _
    ((within_ball (Local.Lengths.act_tuple_le n) θ).trans (.of_le (ball_le_marks h θ))), act_blocks, b,
    len_sigma _ _ fun _ => (act_toMap_within _).trans (ball_within_ball ..), ← sigma_sup]
  congr 2; ext; simp [mem_preact, onMap_column, markMod]

theorem matLen_big_mul_le {u : J → Bop K} (n : ∀ j, ‖s j‖ ≤ 1) (k : ∀ j, ‖u j‖ ≤ 1) (c : ∀ j x y, Commute (u j) (H j x y)) (θ) :
    matLen (big H fun j => u j * s j) θ ≤ matLen (big H s) θ := by
  have w {s : J → Bop K} (n : ∀ j, ‖s j‖ ≤ 1) : (tuple s).act (ball 0) ≲ .pi fun j => markMod (H j) θ :=
    (within_ball (Local.Lengths.act_tuple_le n) θ).trans (.of_le (ball_le_marks h θ))
  rw [matLen_big h n, matLen_big h fun j => mul_le (k j) (n j), add_le_add_iff_left,
    show (tuple fun j => u j * s j) = (Lin.Map.pi fun j => (u j).val).comp (tuple s) by ext; simp, act_comp]
  exact (len_mono_right _ (by rw [act_pi]; gcongr with j; exact act_markMod_le (k j) (c j)) ((w n).act _)).trans (len_act_le _ _ _ (w n))

theorem matLen_big_le (n : ∀ j, ‖s j‖ ≤ 1) (Y : J → K.Sub Unit) (p : 0 ≤ θ) : matLen (big H s) θ ≤ opLength s Y θ + ∑ j, markLen (H j) (Y j) θ := by
  have b : ball θ ≤ .pi fun j => markMod (H j) θ := (ball_le_marks h θ)
  have e (j) : markLen (H j) (Y j) θ = len (lat (Y j)) (markMod (H j) θ) + matLen (H j).toCols₂ θ := by
    have := act_toMap_within (H j).toCols₂
    have := (Within.of_le (act_mono _ (inf_le_right : lat (Y j) ≤ _))).trans (act_toMap_within (H j).toCols₁)
    rw [markLen, len_sup_eq _ _ _, len_act_eq _ _ _ (by within)]; rfl
  have w : lat (.pi Y) ⊔ ball θ ≲ .pi fun j => markMod (H j) θ := .trans (by within) (.of_le b)
  have := within_ball (Local.Lengths.act_tuple_le n) 0
  grw [matLen_big h n, len_triangle _ (lat (.pi Y) ⊔ ball θ) _ (by within) w, ← Local.Lengths.opLength_eq n p, len_sup_le _ _ _ w, len_of_le b,
    show lat (.pi Y) = .pi fun j => lat (Y j) by simp, len_pi _ _ fun j => .trans (by within) (.of_le (ball_le_markMod (h j) θ))]
  simp only [e, Finset.sum_add_distrib]; linarith

theorem matLen_big_le_add (n : ∀ j, ‖s' j‖ ≤ 1) (p : 0 ≤ ε) (a : ∀ j u v, (H j u v - H' j u v).len θ ≤ ε) (b : ∀ j, (s j - s' j).len θ ≤ ε) :
    matLen (big H s) θ ≤ matLen (big H' s') θ + Fintype.card ((Σ j, α j) × (Unit ⊕ Σ j, β j)) * (2 * ε) := by
  nth_rw 1 [← add_sub_cancel (big H' s') (big H s)]
  grw [matLen_add_le, matLen_le_sum (_ - _), Finset.sum_le_card_nsmul _ _ (2 * ε), nsmul_eq_mul, Finset.card_univ]
  rintro ⟨u, v⟩ -
  obtain e | ⟨w, e | e⟩ := big_entry u v <;> simp only [Matrix.sub_apply, e]
  · simpa
  · linarith [a _ u.2 w]
  · grw [← sub_add_sub_cancel _ (H u.1 u.2 w * s' u.1), ← mul_sub, ← sub_mul, len_add_le, len_mul_le_right (h ..), len_mul_le_left (n _), a, b, two_mul]

omit h

theorem matLen_big_conj {u v : Bop K} (p : 0 ≤ d) (a : ‖u‖ ≤ (ℓ : ℝ) ^ d) (b : ‖v‖ ≤ (ℓ : ℝ) ^ d) (i : u * v = 1) (c : ∀ j x y, Commute u (H j x y)) (θ) :
    matLen (big H fun j => u * s j * v) θ ≤ matLen (big H s) θ + 2 * d * Nat.card (Σ j, α j) := by
  classical
  convert matLen_conj_le (U := diagonal fun _ => u) (V := diagonal fun _ => v) (fun _ _ => ?_) (fun _ _ => ?_) p (big H s) θ using 2
  · ext x y : 1
    obtain e | ⟨w, e | e⟩ := big_entry x y <;> simp [e, mul_assoc, (c ..).left_comm, i]
  all_goals rw [diagonal_apply]; split; exacts [by assumption, by rw [norm_zero]; positivity]

variable {σ : Scale} [AdicField σ K] {S T : Set Site} {D : ℝ}

structure IsRowSlow (T : Set Site) (D : ℝ) (s : Cl → Bop K) : Prop where
  norm_le (w) : ‖s w‖ ≤ 1
  «on» (w) : (s w).On T
  slow {x : Cl} : ‖x‖ ≤ 1 → ∃ A, IsNatural T A ∧ ∀ ε > 0, ∀ᶠ r in 𝓝 (0 : Cl), ∀ P : Stack σ, P.Fits K T → ∀ w, ‖w‖ ≤ 1 →
    ∃ u : Bop K, u.On (T ∪ P.chart.sites) ∧ ‖u‖ ≤ 1 ∧ (w = x → ∃ v, ‖v‖ ≤ 1 ∧ v * u = 1) ∧
      ∀ θ ∈ Set.Ioc 0 D, (A P (fun i => w • 1 + r • P.thin (fun _ => 0) i) - u * s w).len θ ≤ θ * ε

theorem isInt_scaled (P : Stack σ) {w r : Cl} (a : ‖w‖ ≤ 1) (b : ‖r‖ ≤ 1) : IsInt fun i => w • 1 + r • P.thin (fun _ => 0) i :=
  let ⟨𝕜, x, y⟩ := ((Coef.eventually_mem w).and (Coef.eventually_mem r)).exists
  ⟨𝕜, fun _ u v => 𝕜.int.add_mem (𝕜.int.mul_mem ⟨x, a⟩ (ite_mem ..)) (𝕜.int.mul_mem ⟨y, b⟩
    (𝕜.int.add_mem (diagonal_mem (fun _ => zero_mem _) u v) (𝕜.int.mul_mem (ite_mem ..) (ite_mem ..))))⟩

theorem eventually_rescale {r : Cl} (z : r ≠ 0) (l : ‖r‖ ≤ 1) (p : 0 < d) : ∀ᶠ η in 𝓝[>] 0, ∀ P : Stack σ, P.η = η → P.Fits K T →
    ∃ u v : Bop K, u.On P.chart.sites ∧ ‖u‖ ≤ (ℓ : ℝ) ^ d ∧ ‖v‖ ≤ (ℓ : ℝ) ^ d ∧ u * v = 1 ∧
      ∀ A w, IsNatural T A → ‖w‖ ≤ 1 → A P (fun i => w • 1 + r • P.thin (fun _ => 0) i) = u * A P (P.thin fun _ => w) * v := by
  have N (c : Cl) : ∀ᶠ η in 𝓝[>] 0, ∀ P : Stack σ, P.η = η → ‖ordOp K P.chart fun _ => diagonal fun u => c ^ u.2.1‖ ≤ (ℓ : ℝ) ^ d := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((Real.continuousAt_const_rpow (a := max ‖c‖ 1) (b := 0) (by positivity)).eventually_le_const
      (u := (ℓ : ℝ) ^ d) (by simpa using Real.one_lt_rpow Bop.one_lt p))]
    rintro _ q o P rfl
    rw [Set.mem_Ioi] at q
    refine (norm_ordOp_le _ (by positivity) (.of_forall fun i u v => ?_)).trans o
    rw [diagonal_apply]; split
    · rw [norm_pow, ← Real.rpow_mul_natCast (by positivity)]
      refine (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ 1) _).trans ((Real.rpow_natCast ..).ge.trans ?_)
      exact Real.rpow_le_rpow_of_exponent_le (le_max_right ..) ((Nat.le_floor_iff (by positivity)).1 u.2.2.le)
    · rw [norm_zero]; positivity
  filter_upwards [N r, N r⁻¹] with η a b P e f
  have o (c : Cl) := ordinary_powers (V := P.HarnackMatrixIndex) c fun _ => Prod.snd
  have I : ((ordOp K P.chart fun _ => diagonal fun u => r ^ u.2.1) * ordOp K P.chart fun _ => diagonal fun u => r⁻¹ ^ u.2.1) = 1 := by
    rw [← ordOp_mul _ (o _) (o _), ordOp_eq_one, ← f.one]; simp [z]
  refine ⟨_, _, on_ordOp .., a P e, b P e, I, fun A w h k => ?_⟩
  have := h.natural 0 f (isInt_scaled P k l) (isInt_thin fun _ => k) (o r) le_rfl fun i u v => by
    simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul]
    simp only [Stack.thin, Matrix.add_apply, Matrix.smul_apply, diagonal_apply, one_apply, kroneckerMap_apply, jordan, of_apply]
    split_ifs <;> simp_all [pow_succ, mul_comm]
  rw [← sub_eq_zero.1 (norm_le_zero_iff.1 this), mul_assoc, I, mul_one]

theorem isTame_big {s : J → Cl → Bop K} (slow : ∀ j, IsRowSlow T D (s j)) (c : (S ∪ T).Countable) (off : Disjoint T S)
    {H : Cl → ∀ j, Matrix (α j) (Unit ⊕ β j) (Bop K)} {B : ∀ j, α j → Unit ⊕ β j → _} (h : ∀ j u v, Lifts S (H · j u v) (B j u v)) :
    IsTame σ K D fun θ w => matLen (big (H w) (s · w)) θ := by
  intro x lx
  choose A nat near using fun j => (slow j).slow lx
  refine ⟨_, _, inferInstance, inferInstance, _, fun P W => big (fun j => .of fun u v => B j u v P W) (A · P W), c, fun u v => ?_, fun θ m ε p => ?_⟩
  · obtain e | ⟨w, e | e⟩ := big_entry u v <;> simp only [e]
    exacts [.const (c := 0) .zero (by simp), (h ..).1.mono Set.subset_union_left, ((h ..).1.mono Set.subset_union_left).mul ((nat _).mono Set.subset_union_right)]
  have pθ := m.1
  obtain ⟨d, pd, small⟩ := exists_pos_mul_lt p (Fintype.card ((Σ j, α j) × (Unit ⊕ Σ j, β j)) * 4 * θ + 2 * Nat.card (Σ j, α j))
  obtain ⟨r, ⟨near, lr⟩, nz⟩ := ((((eventually_all.2 (near · d pd)).and (tendsto_norm_zero.eventually_le_const one_pos)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  filter_upwards [eventually_rescale (K := K) (T := T) nz lr pd, eventually_all.2 fun j => eventually_all.2 fun u => eventually_all.2 fun v => (h j u v).slow d pd]
    with η scale thin P e f
  have fS := f.mono Set.subset_union_left
  have fT := f.mono Set.subset_union_right
  obtain ⟨a, b, oa, na, nb, inv, conj⟩ := scale P e fT
  have C {u : Bop K} (o : u.On (T ∪ P.chart.sites)) (w j x y) : Commute u (H w j x y) := o.commute ((h j x y).2 w) (off.union_left fS.off.symm)
  replace oa := oa.mono (Set.subset_union_right (s := T))
  have symm (a b : Bop K) : (a - b).len θ = (b - a).len θ := by rw [← neg_sub, Bop.len, lattice_neg]; rfl
  suffices ∀ w, ‖w‖ ≤ 1 → letI L := matLen (big (fun j => .of fun u v => B j u v P (P.thin fun _ => w)) (A · P (P.thin fun _ => w))) θ
      (w = x → matLen (big (H w) (s · w)) θ ≤ L + ε) ∧ L ≤ matLen (big (H w) (s · w)) θ + ε from ⟨(this x lx).1 rfl, fun w l => (this w l).2⟩
  intro w l
  choose u ou nu unit close using fun j => near j P fT w l
  have nH (j x y) := (h j x y).3 l
  have nB (j x y) := (h j x y).norm_le fS (isInt_thin fun _ => l)
  have ns (j) := mul_le (nu j) ((slow j).1 w)
  have cl (j x y) : (B j x y P (P.thin fun _ => w) - H w j x y).len θ ≤ θ * d := by
    grw [len_le_rank (t := 0) (by simpa [sub_eq_add_neg] using add_le (nB ..) ((norm_neg _).trans_le (nH ..))) pθ.le, sub_zero, thin j x y P e fS w l]
  have q : 0 ≤ θ * d := by positivity
  simp only [conj _ _ (nat _) l] at close
  constructor
  · rintro rfl
    choose v nv unit using fun j => unit j rfl
    have h₁ := matLen_big_mul_le nH ns nv (fun j => C ((ou j).of_mul_eq_one (mul_eq_one_comm.1 (unit j))) w j) θ
    have h₂ := matLen_big_le_add nH (fun j => conj _ _ (nat j) l ▸ (nat j).norm_le fT (isInt_scaled P l lr)) q (H' := H w) (by simp [q])
      fun j => (symm ..).trans_le (close j θ m)
    have h₃ := matLen_big_conj (s := (A · P (P.thin fun _ => w))) pd.le na nb inv (C oa w) θ
    have h₄ := matLen_big_le_add (s := (A · P (P.thin fun _ => w))) (H' := fun j => .of fun u v => B j u v P (P.thin fun _ => w)) nH
      (fun j => (nat j).norm_le fT (isInt_thin fun _ => l)) q (fun j x y => (symm ..).trans_le (cl j x y)) (by simp [q])
    simp only [← mul_assoc, unit, one_mul] at h₁
    linarith
  · have h₁ := matLen_big_mul_le nH (fun j => (slow j).1 w) nu (fun j => C (ou j) w j) θ
    have h₂ := matLen_big_le_add nH ns q (H' := H w) (by simp [q]) fun j => close j θ m
    have h₃ := matLen_big_conj (s := (a * A · P (P.thin fun _ => w) * b)) pd.le nb na (mul_eq_one_comm.1 inv) (C (oa.of_mul_eq_one inv) w) θ
    have h₄ := matLen_big_le_add (s := (A · P (P.thin fun _ => w))) (H := fun j => .of fun u v => B j u v P (P.thin fun _ => w)) nB
      (fun j => (nat j).norm_le fT (isInt_thin fun _ => l)) q cl (by simp [q])
    have k (y) : b * (a * y * b) * a = y := by rw [mul_assoc, mul_assoc, mul_eq_one_comm.1 inv, mul_one, ← mul_assoc, mul_eq_one_comm.1 inv, one_mul]
    simp only [k] at h₃
    linarith

end SteinbergForms.Sheets.Zeros
