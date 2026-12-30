import Gln.GaussianModel.RankTwo.Planes.Polynomials.AdmissibleRing
import Gln.GaussianModel.RankTwo.Planes.Matrices.AdditiveFunctor

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Polynomial Finset Topology
open GaussianFoundations.Motives (Qbar)
attribute [local irreducible] modByMonic divByMonic
variable {τ : Scale} {α κ κ' κ'' μ : Type} [Finite κ] [Finite κ'] [Finite κ''] [Finite μ] {R : (τ → Qbar) → Prop} {f g : τ → Qbar[X]} {k l n : τ → ℕ}
  {Q : Width τ} {s t v : ℝ} {S T : τ → Qbar[X] → Qbar[X]}

def Width.DegLe (Q : Width τ) (f : τ → Qbar[X]) (t : ℝ) : Prop := ∃ n, Q.Ratio n t ∧ ∀ᶠ i in τ.𝒰, (f i).natDegree ≤ n i

theorem IsMonic.degLe (h : IsMonic R Q f t) : Q.DegLe f t := ⟨_, h.ratio, by simp⟩

theorem Width.DegLe.const (x : τ → Qbar) : Q.DegLe (fun i => C (x i)) 0 := ⟨_, Q.ratio_const 0, by simp⟩

theorem Width.DegLe.mul : Q.DegLe f s → Q.DegLe g t → Q.DegLe (fun i => f i * g i) (s + t)
  | ⟨_, r, h⟩, ⟨_, r', h'⟩ => ⟨_, Q.ratio_add r r', (h.and h').mono fun _ h => natDegree_mul_le_of_le h.1 h.2⟩

theorem degree_cut_lt (p : Qbar[X]) (n : ℕ) : (p %ₘ X ^ n).degree < n := by simpa using degree_modByMonic_lt p (monic_X_pow n)

theorem cut_eq_self {p : Qbar[X]} {n : ℕ} (h : p.degree < n) : p %ₘ X ^ n = p := (modByMonic_eq_self_iff (monic_X_pow n)).2 (by simpa)

theorem cut_cut_eq (p : Qbar[X]) (m n : ℕ) : p %ₘ X ^ m %ₘ X ^ n = p %ₘ X ^ min n m := by ext; simp [coeff_modByMonic_X_pow, ite_and]

theorem operMatrix_mul {i} (h : IsLinearMap Qbar (T i)) : operMatrix k l T i * operMatrix l n S i = operMatrix k n (fun i p => T i (S i p %ₘ X ^ l i)) i := by
  ext u v
  have e (p : Qbar[X]) : p %ₘ X ^ l i = ∑ j ∈ range (l i), p.coeff j • X ^ j := by ext; simp [coeff_modByMonic_X_pow]
  simp only [operMatrix, Matrix.mul_apply, Matrix.of_apply]
  rw [e, ← h.mk'_apply, map_sum]; simp [Finset.sum_range, mul_comm]

namespace Acts
variable {L L' : Lin} (𝒜 : Acts Q R L) {x : κ → L.M} {Y : L.Sub Unit} [PolyClosed R] [Q.Linear]

theorem _root_.RankTwoForms.Planes.IsOper.block (h : IsOper R T) {c : ℕ} : Entries R (operMatrix k (fun i => c * Q i) T) := h.entries (Width.Linear.short.mul c)

theorem oper_congr_cut (h : IsOper R T) (e : ∀ᶠ i in τ.𝒰, ∀ p : Qbar[X], p.degree < (Nat.card κ * Q i : ℕ) →
    T i p %ₘ X ^ (Nat.card κ' * Q i) = S i p %ₘ X ^ (Nat.card κ' * Q i)) : 𝒜.oper κ κ' T = 𝒜.oper κ κ' S :=
  𝒜.op_congr _ _ h.block (e.mono fun i e => Matrix.ext fun u v => by
    simpa [operMatrix, coeff_modByMonic_X_pow] using congrArg (coeff · u) (e (X ^ v.1) (by rw [degree_X_pow]; exact Nat.cast_lt.2 v.2)))

theorem oper_congr (h : IsOper R T) (e : ∀ᶠ i in τ.𝒰, ∀ p, T i p = S i p) : 𝒜.oper κ κ' T = 𝒜.oper κ κ' S :=
  𝒜.oper_congr_cut h (e.mono fun _ e _ _ => by rw [e])

omit [PolyClosed R] [Q.Linear] in
theorem oper_ext (e : ∀ i p, T i p = S i p) : 𝒜.oper κ κ' T x = 𝒜.oper κ κ' S x := by rw [funext₂ e]

omit [Q.Linear] in
@[simp] theorem oper_zero : 𝒜.oper κ κ' (fun _ _ => 0) = 0 := 𝒜.op_zero ..

theorem oper_add (h : IsOper R T) (h' : IsOper R S) : (𝒜.oper κ κ' fun i p => T i p + S i p) = 𝒜.oper κ κ' T + 𝒜.oper κ κ' S := by
  rw [oper, oper, oper, ← 𝒜.op_add _ _ h.block h'.block]; unfold operMatrix; simp only [coeff_add, Matrix.of_add_of, Pi.add_def]

theorem oper_sub (h : IsOper R T) (h' : IsOper R S) : (𝒜.oper κ κ' fun i p => T i p - S i p) = 𝒜.oper κ κ' T - 𝒜.oper κ κ' S := by
  simp [eq_sub_iff_add_eq, ← 𝒜.oper_add (h.sub h') h']

theorem oper_sum {s : Finset α} {T : α → τ → Qbar[X] → Qbar[X]} (h : ∀ j ∈ s, IsOper R (T j)) :
    (𝒜.oper κ κ' fun i p => ∑ j ∈ s, T j i p) = ∑ j ∈ s, 𝒜.oper κ κ' (T j) := by
  refine .trans ?_ (𝒜.op_sum _ _ fun j m => (h j m).block); unfold oper; congr; ext; simp [operMatrix, Matrix.sum_apply]

theorem oper_oper_cut (h : IsOper R T) (h' : IsOper R S) (x) :
    𝒜.oper κ' κ'' T (𝒜.oper κ κ' S x) = 𝒜.oper κ κ'' (fun i p => T i (S i p %ₘ X ^ (Nat.card κ' * Q i))) x := by
  simp only [oper, 𝒜.op_op _ _ _ h.block h'.block, operMatrix_mul (h.1 _)]

theorem oper_oper (h : IsOper R T) (h' : IsOper R S) (l : ∀ i p, (S i p).degree ≤ p.degree) (x) :
    𝒜.oper κ κ' T (𝒜.oper κ κ S x) = 𝒜.oper κ κ' (fun i p => T i (S i p)) x := by
  rw [𝒜.oper_oper_cut h h', 𝒜.oper_congr_cut (κ := κ) (S := fun i p => T i (S i p %ₘ X ^ (Nat.card κ * Q i))) (h.comp h') (.of_forall fun i p d => by rw [cut_eq_self ((l i p).trans_lt d)])]

theorem oper_mem (h : IsOper R T) (s : 𝒜.Stable Y) (m : x ∈ Y.pow κ) : 𝒜.oper κ κ' T x ∈ Y.pow κ' := 𝒜.op_mem_pow _ _ h.block s m

theorem oper_mem_right (h : IsOper R T) {Y : L.Sub μ} (s : 𝒜.Stable Y) {x} (m : x ∈ Y.right κ) : (𝒜.oper κ κ' T).left μ x ∈ Y.right κ' :=
  𝒜.op_mem_right _ _ h.block s m

omit [PolyClosed R] [Q.Linear] in
theorem cut_eq (v) : 𝒜.cut κ v = 𝒜.rem κ fun i => X ^ Q.len v i := by simp [cut, jet, rem]

theorem oper_rem_X_pow (h : IsOper R T) (n : τ → ℕ) (x) :
    𝒜.oper κ κ' T (𝒜.rem κ (fun i => X ^ n i) x) = 𝒜.oper κ κ' (fun i p => T i (p %ₘ X ^ n i)) x := 𝒜.oper_oper h (.cut n) (fun _ _ => degree_modByMonic_le_left) x

theorem rem_rem_X_pow (k n : τ → ℕ) (x) : 𝒜.rem κ (fun i => X ^ k i) (𝒜.rem κ (fun i => X ^ n i) x) = 𝒜.rem κ (fun i => X ^ min (k i) (n i)) x := by
  simpa only [cut_cut_eq] using! 𝒜.oper_rem_X_pow (κ' := κ) (.cut k) n x

variable [Ranked L]

theorem rk_rem_X_pow (h : Q.Ratio n t) : rk (𝒜.rem κ fun i => X ^ n i).range = min t (Nat.card κ) := by
  let A := Space.monomials Q κ
  let k i := min (n i) (Nat.card κ * Q i)
  let B := A.comap (ι' := fun i => Fin (k i)) (fun _ => Fin.castLE (min_le_right ..)) (.of_forall fun _ => Fin.castLE_injective _)
  have a : Entries R (operMatrix k (fun i => Nat.card κ * Q i) _) := IsOper.id.block
  have b : Entries R (operMatrix (fun i => Nat.card κ * Q i) k _) := IsOper.id.entries ((Q.short_of_ratio h).mono (.of_forall fun _ => min_le_left ..))
  have e : (𝒜.rem κ fun i => X ^ n i) = (𝒜.op B A (operMatrix _ _ fun _ p => p)).comp (𝒜.op A B (operMatrix _ _ fun _ p => p)) := by
    simp only [𝒜.op_comp A B A b a, operMatrix_mul (T := fun _ p => p) LinearMap.id.isLinear]
    exact 𝒜.oper_congr_cut (.cut n) (.of_forall fun i p d => by simp [cut_cut_eq, k, min_comm])
  have back y (m : y ∈ 𝒜.sub B) : 𝒜.op A B (operMatrix _ _ fun _ p => p) (𝒜.op B A (operMatrix _ _ fun _ p => p) y) = y := by
    rw [𝒜.op_op B A B a b]; refine .trans ?_ ((𝒜.mem_sub B).1 m); congr; ext i u v
    rw [operMatrix_mul (T := fun _ p => p) LinearMap.id.isLinear]
    simp [operMatrix, coeff_modByMonic_X_pow, u.2.trans_le (min_le_right ..), Matrix.one_apply, Fin.ext_iff]
  have r : rk (𝒜.sub B) = min t (Nat.card κ) := 𝒜.rk_sub B ((Tendsto.min h tendsto_const_nhds).congr fun i => by
    simp [k, ← min_div_div_right, (Q.pos i).ne'])
  rw [e, ← r, Lin.Map.range, Lin.Map.image_comp]
  exact le_antisymm ((Lin.Map.rk_image_le ..).trans (rk_mono (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (𝒜.op_mem A B a x))))
    ((rk_mono fun y m => Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_image.2 ⟨y, Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_top, back y m⟩, rfl⟩, back y m⟩).trans (Lin.Map.rk_image_le ..))

theorem rem_X_pow (h : Q.Ratio n t) : (𝒜.rem κ fun i => X ^ n i) = 𝒜.cut κ t := by
  have key {k n} (h : Q.Ratio k t) (h' : Q.Ratio n t) : (𝒜.rem κ fun i => X ^ k i) = 𝒜.rem κ fun i => X ^ min (k i) (n i) := by
    have r : Q.Ratio (fun i => min (k i) (n i)) t := by simpa [Width.Ratio, min_div_div_right] using Tendsto.min h h'
    have e := eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_top, 𝒜.rem_rem_X_pow k n x⟩))
      ((𝒜.rk_rem_X_pow (κ := κ) h).trans (𝒜.rk_rem_X_pow r).symm).le
    ext1 x
    obtain ⟨y, -, e⟩ := Lin.Map.mem_image.1 (e.ge (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩))
    exact e.symm.trans (by simpa [rem_rem_X_pow, min_comm] using congrArg (𝒜.rem κ fun i => X ^ n i) e)
  have r := Q.ratio_len (ge_of_tendsto' h fun _ => by positivity)
  rw [cut_eq, key h r, key r h]; simp only [min_comm]

theorem rk_polys_eq_min (p : 0 ≤ v) : rk (𝒜.polys κ v) = min v (Nat.card κ) := by rw [polys, cut_eq, 𝒜.rk_rem_X_pow (Q.ratio_len p)]

theorem rk_polys (p : 0 ≤ v) (l : v ≤ Nat.card κ) : rk (𝒜.polys κ v) = v := by rw [𝒜.rk_polys_eq_min p, min_eq_left l]

omit [Ranked L] in
theorem cut_cut (s t x) : 𝒜.cut κ s (𝒜.cut κ t x) = 𝒜.cut κ (min s t) x := by
  have e i : Q.len (min s t) i = _ := Monotone.map_min (f := (Q.len · i)) fun _ _ l => Q.len_mono l i
  simp only [cut_eq, rem_rem_X_pow, e]

omit [Ranked L] in
theorem mem_polys : x ∈ 𝒜.polys κ v ↔ 𝒜.cut κ v x = x :=
  Lin.Map.mem_image.trans ⟨fun ⟨y, _, e⟩ => by rw [← e, cut_cut, min_self], fun h => ⟨x, trivial, h⟩⟩

omit [Ranked L] in
@[gcongr] theorem polys_mono (l : s ≤ t) : 𝒜.polys κ s ≤ 𝒜.polys κ t := fun x m => by rw [mem_polys, ← 𝒜.mem_polys.1 m, cut_cut, min_eq_right l]

theorem polys_eq_top (l : Nat.card κ ≤ v) : 𝒜.polys κ v = ⊤ := eq_of_le_of_rk_le le_top (by simp [𝒜.rk_polys_eq_min ((Nat.cast_nonneg _).trans l), l])

omit [Ranked L] [Q.Linear] in
@[simp] theorem polys_zero : 𝒜.polys κ 0 = ⊥ := by simp [polys, cut, jet]

@[simp] theorem oper_id : 𝒜.oper κ κ (fun _ p => p) = 1 := Lin.Map.ext fun x => by
  refine .trans ?_ (𝒜.mem_polys.1 ((𝒜.polys_eq_top le_rfl).ge (x := x) trivial))
  rw [cut_eq]; congr 1
  exact 𝒜.oper_congr_cut .id (.of_forall fun i p d => by simp only [Q.len_nat, cut_cut_eq, min_self])

theorem oper_cut_congr (h : IsOper R T) (h' : IsOper R S) (r : Q.Ratio k t) (r' : Q.Ratio n t) :
    (𝒜.oper κ κ' fun i p => T i (S i p %ₘ X ^ k i)) = 𝒜.oper κ κ' fun i p => T i (S i p %ₘ X ^ n i) := by
  obtain ⟨c, l⟩ := exists_nat_gt t
  have key {n} (r : Q.Ratio n t) x : 𝒜.oper κ κ' (fun i p => T i (S i p %ₘ X ^ n i)) x = 𝒜.oper _ κ' T (𝒜.cut (Fin c) t (𝒜.oper κ _ S x)) := by
    rw [← 𝒜.rem_X_pow r, 𝒜.oper_rem_X_pow h, 𝒜.oper_oper_cut (h.comp (.cut n)) h']; congr 1
    exact 𝒜.oper_congr ((h.comp (.cut n)).comp h') ((Q.le_len r l).mono fun i l p => by rw [cut_cut_eq, Nat.card_fin, ← Q.len_nat, min_eq_left l])
  ext1 x; rw [key r, key r']

theorem oper_congr_on (h : IsOper R T) (h' : IsOper R S) (m : x ∈ 𝒜.polys κ v) (r : Q.Ratio n v)
    (e : ∀ᶠ i in τ.𝒰, ∀ p : Qbar[X], p.degree < n i → T i p = S i p) : 𝒜.oper κ κ' T x = 𝒜.oper κ κ' S x := by
  rw [← 𝒜.mem_polys.1 m, ← 𝒜.rem_X_pow r, 𝒜.oper_rem_X_pow h, 𝒜.oper_rem_X_pow h', 𝒜.oper_congr (h.comp (.cut n)) (e.mono fun _ e p => e _ (degree_cut_lt p _))]

theorem oper_oper_on (h : IsOper R T) (h' : IsOper R S) (m : x ∈ 𝒜.polys κ v) (r : Q.Ratio n v) (r' : Q.Ratio k t)
    (e : ∀ᶠ i in τ.𝒰, ∀ p : Qbar[X], p.degree < n i → (S i p).degree < k i) (l : t ≤ Nat.card κ') :
    𝒜.oper κ' κ'' T (𝒜.oper κ κ' S x) = 𝒜.oper κ κ'' (fun i p => T i (S i p)) x := by
  have q : Q.Ratio (fun i => min (Nat.card κ' * Q i) (k i)) t := min_eq_right l ▸ (Tendsto.min tendsto_const_nhds r').congr fun i => by
    simp [← min_div_div_right, (Q.pos i).ne']
  have c := h'.comp (.cut n)
  replace e := e.mono fun i e p => cut_eq_self (e _ (degree_cut_lt p _))
  rw [← 𝒜.mem_polys.1 m, ← 𝒜.rem_X_pow r, 𝒜.oper_rem_X_pow h', 𝒜.oper_rem_X_pow (h.comp h'), 𝒜.oper_oper_cut h c]; congr 1
  exact (𝒜.oper_congr ((h.comp (.cut _)).comp c) (e.mono fun i e p => by rw [← cut_cut_eq, e])).trans
    ((𝒜.oper_cut_congr h c q r').trans (𝒜.oper_congr ((h.comp (.cut _)).comp c) (e.mono fun i e p => by rw [e])))

theorem oper_mem_polys (h : IsOper R S) (m : x ∈ 𝒜.polys κ v) (r : Q.Ratio n v) (r' : Q.Ratio k t)
    (e : ∀ᶠ i in τ.𝒰, ∀ p : Qbar[X], p.degree < n i → (S i p).degree < k i) : 𝒜.oper κ κ' S x ∈ 𝒜.polys κ' t := by
  obtain l | l := le_total t (Nat.card κ')
  · rw [mem_polys, ← 𝒜.rem_X_pow r', rem, 𝒜.oper_oper_on (.cut k) h m r r' e l]
    exact 𝒜.oper_congr_on ((IsOper.cut k).comp h) h m r (e.mono fun _ e p d => cut_eq_self (e p d))
  · simp [𝒜.polys_eq_top l]

theorem oper_mem_of_le (h : IsOper R S) (l : ∀ i p, (S i p).degree ≤ p.degree) (z : 0 ≤ v) (m : x ∈ 𝒜.polys κ v) : 𝒜.oper κ κ' S x ∈ 𝒜.polys κ' v :=
  𝒜.oper_mem_polys h m (Q.ratio_len z) (Q.ratio_len z) (.of_forall fun i p => (l i p).trans_lt)

theorem degree_mul_lt_add {f p : Qbar[X]} {k n : ℕ} (h : f.natDegree ≤ k) (d : p.degree < n) : (f * p).degree < (n + k : ℕ) := by
  obtain rfl | z := eq_or_ne p 0
  · rw [mul_zero]; exact WithBot.bot_lt_coe _
  have := (natDegree_lt_iff_degree_lt z).2 d
  exact degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt (by omega)))

theorem oper_mul (h : IsOper R T) (p : IsPoly R f) (d : Q.DegLe f t) (m : x ∈ 𝒜.polys κ v) (z : 0 ≤ v) (l : v + t ≤ Nat.card κ) :
    𝒜.oper κ κ' T (𝒜.mul κ f x) = 𝒜.oper κ κ' (fun i p => T i (f i * p)) x :=
  let ⟨_, r, d⟩ := d
  𝒜.oper_oper_on h (.mul p) m (Q.ratio_len z) (Q.ratio_add (Q.ratio_len z) r) (d.mono fun _ d _ => degree_mul_lt_add d) l

theorem mul_mem_polys (p : IsPoly R f) (d : Q.DegLe f t) (m : x ∈ 𝒜.polys κ v) (z : 0 ≤ v) : 𝒜.mul κ f x ∈ 𝒜.polys κ (v + t) :=
  let ⟨_, r, d⟩ := d
  𝒜.oper_mem_polys (.mul p) m (Q.ratio_len z) (Q.ratio_add (Q.ratio_len z) r) (d.mono fun _ d _ => degree_mul_lt_add d)

@[simp] theorem mul_one : 𝒜.mul κ (fun _ => 1) = 1 := by simp only [mul, one_mul, oper_id]

omit [Ranked L]

theorem mul_mul (p : IsPoly R f) (q : IsPoly R g) (x) : 𝒜.mul κ f (𝒜.mul κ g x) = 𝒜.mul κ (fun i => f i * g i) x := by
  rw [mul, mul, 𝒜.oper_oper_cut (.mul p) (.mul q)]; symm; apply DFunLike.congr_fun
  exact 𝒜.oper_congr_cut (.mul (p.mul q)) (.of_forall fun i _ _ => by rw [mul_assoc, mul_modByMonic, mul_modByMonic (f i) (_ %ₘ _), cut_cut_eq, min_self])

theorem mul_add (p : IsPoly R f) (q : IsPoly R g) : (𝒜.mul κ fun i => f i + g i) = 𝒜.mul κ f + 𝒜.mul κ g := by
  simpa only [mul, add_mul] using 𝒜.oper_add (.mul p) (.mul q)

theorem mul_sub (p : IsPoly R f) (q : IsPoly R g) : (𝒜.mul κ fun i => f i - g i) = 𝒜.mul κ f - 𝒜.mul κ g := by
  simpa only [mul, sub_mul] using 𝒜.oper_sub (.mul p) (.mul q)

theorem mul_congr (p : IsPoly R f) (e : ∀ᶠ i in τ.𝒰, f i = g i) : 𝒜.mul κ f = 𝒜.mul κ g := 𝒜.oper_congr (.mul p) (e.mono fun _ e _ => by rw [e])

theorem mul_mem (p : IsPoly R f) (s : 𝒜.Stable Y) (m : x ∈ Y.pow κ) : 𝒜.mul κ f x ∈ Y.pow κ := 𝒜.oper_mem (.mul p) s m

theorem oper_C_mul {d} (r : R d) (h : IsOper R T) (x k) :
    𝒜.oper κ κ' (fun i p => C (d i) * T i p) x k = 𝒜.act (fun i => d i • 1) (fun _ => 𝒜.oper κ κ' T x k) () := by
  refine .trans ?_ (𝒜.op_smul _ _ r h.block x k); exact congrArg (𝒜.op _ _ · x k) (by ext; simp [operMatrix])

end Acts
end RankTwoForms.Planes
