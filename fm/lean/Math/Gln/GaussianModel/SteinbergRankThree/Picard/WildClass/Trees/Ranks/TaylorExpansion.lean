import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.Spanning
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Ideal

noncomputable section

namespace SteinbergRankThree.Lam.Shear

open Half Function Finset Filter
open scoped NNReal

variable [Datum] {ι : Type} [DecidableEq ι] {α : Type*} {𝕜 : Coef} (φ : ι → (ι → Hs) → Hs) {a a' : ι → ℕ} {n : ℕ} {b c : ι} {l : List ι}
  {f g : (ι → Hs) → Cl}

def Free (b : ι) (g : (ι → Hs) → α) : Prop := ∀ z y, g (update z b y) = g z

inductive Sorted : List ι → Prop
  | nil : Sorted []
  | cons {b : ι} {l : List ι} : Free b (φ b) → (∀ c ∈ l, c ≠ b ∧ Free b (φ c)) → Sorted l → Sorted (b :: l)

def slope (b : ι) (e : Jet Hs n) (f : (ι → Hs) → Cl) (z : ι → Hs) : Cl := jetOf n (φ b z) (fun y => f (update z b y)) e

def power (b : ι) (e : Jet Hs n) (z : ι → Hs) : Cl := monomialAt (φ b z) e.1 (z b)

variable (a) in
@[reducible] def Idx : List ι → Type
  | [] => Unit
  | b :: l => Jet Hs (a b) × Idx l

instance Idx.fintype : ∀ l, Fintype (Idx a l)
  | [] => (inferInstance : Fintype Unit)
  | _ :: l => @instFintypeProd _ _ _ (fintype l)

def coef : ∀ {l}, Idx a l → ((ι → Hs) → Cl) → (ι → Hs) → Cl
  | [], _, f => f
  | b :: _, d, f => coef d.2 (slope φ b d.1 f)

def term : ∀ {l}, Idx a l → (ι → Hs) → Cl
  | [], _ => 1
  | b :: _, d => term d.2 * power φ b d.1

variable (a l) in
def expand (f : (ι → Hs) → Cl) : (ι → Hs) → Cl := ∑ d : Idx a l, coef φ d f * term φ d

variable (𝕜 a l) in
inductive Flat [Fintype ι] : ((ι → Hs) → Cl) → Prop
  | zero : Flat 0
  | add {f g : _} : Flat f → Flat g → Flat (f + g)
  | of {b : ι} {f : _} : b ∈ l → IsFn 𝕜 f → (∀ z, taylorPoly (a b) (φ b z) (fun y => f (update z b y)) = 0) → Flat f

variable {φ}

omit [DecidableEq ι] in
theorem card_idx : ∀ l, Fintype.card (Idx a l) = (l.map fun b => Fintype.card (Jet Hs (a b))).prod
  | [] => rfl
  | _ :: l => (Fintype.card_prod ..).trans (congrArg _ (card_idx l))

@[simp] theorem expand_nil : expand φ a [] f = f := (Fintype.sum_unique (ι := Unit) _).trans (mul_one f)

theorem expand_cons : expand φ a (b :: l) f = ∑ e : Jet Hs (a b), expand φ a l (slope φ b e f) * power φ b e :=
  (Fintype.sum_prod_type _).trans (by simp only [expand, sum_mul, coef, term, mul_assoc])

theorem Free.coef (h : Free b f) (k : ∀ c ∈ l, c ≠ b ∧ Free b (φ c)) (d : Idx a l) : Free b (coef φ d f) := by
  induction l generalizing f with
  | nil => exact h
  | cons c l i =>
    obtain ⟨⟨n, e⟩, k⟩ := List.forall_mem_cons.1 k
    exact i (fun z y => by simp only [slope, e z, update_comm n.symm, h _ y]) k _

theorem free_term (k : ∀ c ∈ l, c ≠ b ∧ Free b (φ c)) (d : Idx a l) : Free b (term φ d) := fun z y => by
  induction l with
  | nil => rfl
  | cons c l i =>
    obtain ⟨⟨n, e⟩, k⟩ := List.forall_mem_cons.1 k
    simp [term, power, i k, e z, n]

theorem Sorted.free (s : Sorted φ l) (m : b ∈ l) : Free b (φ b) := by induction s <;> grind

theorem Sorted.coef_congr (s : Sorted φ l) (d : Idx a l) (f) {y z : ι → Hs} (h : ∀ b ∉ l, y b = z b) : coef φ d f y = coef φ d f z := by
  induction s generalizing f y with
  | nil => exact congrArg f (funext (by simpa using h))
  | @cons b l e k _ i =>
    refine (Free.coef (f := slope φ b d.1 f) (fun z y => by simp [slope, e z]) k d.2 y (z b)).symm.trans (i _ _ fun c m => ?_)
    by_cases n : c = b <;> simp [n, m, h]

variable [Fintype ι]

theorem eventually_slice (h : IsFn 𝕜 f) (z b) : ∀ᶠ 𝕜' : Coef in atTop, IsFn 𝕜' fun y => f (update z b y) :=
  IsGraph.eventually_slice ⟨f, mem_Fn.2 h⟩ z b

theorem isFn_slope (p : IsFn 𝕜 (φ b)) (h : IsFn 𝕜 f) (e : Jet Hs n) : IsFn 𝕜 (slope φ b e f) := by
  refine isFn_coeff_taylor (F := fun z y => f (update z b y)) (h.comp (isFn_pi fun c => ?_)) p _
  simp only [update_apply]; split_ifs <;> is_fn

omit [DecidableEq ι] in
theorem isFn_power (p : IsFn 𝕜 (φ b)) (e : Jet Hs n) : IsFn 𝕜 (power φ b e) := by
  unfold power monomialAt; exact .prod fun v _ => (((isFn_coord v).comp (isFn_apply b)).sub ((isFn_coord v).comp p)).pow (e.1 v)

theorem slope_mul (k : Free b g) (h : IsFn 𝕜 f) (e : Jet Hs n) : slope φ b e (g * f) = g * slope φ b e f := funext fun z => by
  obtain ⟨_, s⟩ := (eventually_slice h z b).exists
  simpa [slope, jetOf, k z, Pi.smul_def] using congr(($(s.taylor_smul (g z) (φ b z))).coeff e.1)

theorem isLinear_slope (p : IsFn 𝕜 (φ b)) (e : Jet Hs n) : IsLinear 𝕜 (slope φ b e) where
  isFn h := isFn_slope p h e
  add h k := funext fun z => by
    obtain ⟨_, s, t⟩ := ((eventually_slice h z b).and (eventually_slice k z b)).exists
    exact congr(($(s.taylor_add t (φ b z))).coeff e.1)
  smul {c} _ _ h := slope_mul (g := fun _ => c) (fun _ _ => rfl) h e

namespace Flat

theorem isFn (h : Flat 𝕜 φ a l f) : IsFn 𝕜 f := by
  induction h with
  | zero => exact isFn_zero
  | add _ _ a b => exact a.add b
  | of _ h => exact h

theorem sum {s : Finset α} {f : α → (ι → Hs) → Cl} (h : ∀ k, Flat 𝕜 φ a l (f k)) : Flat 𝕜 φ a l (∑ k ∈ s, f k) :=
  sum_induction _ _ (fun _ _ => add) zero fun k _ => h k

theorem mono (h : Flat 𝕜 φ a l f) (k : a' ≤ a) {l'} (s : l ⊆ l') : Flat 𝕜 φ a' l' f := by
  induction h with
  | zero => exact zero
  | add _ _ a b => exact a.add b
  | of m h e => exact of (s m) h fun z => taylorPoly_eq_zero.2 fun d l => taylorPoly_eq_zero.1 (e z) d (l.trans_le (k _))

theorem subst (h : Flat 𝕜 φ a l f) (i : IsFn 𝕜 g) {φ'} (k : ι → GL (Fin 3) ℚ_[ℓ]) (q : ∀ b ∈ l, ∀ z, φ b (k • z) = k b • φ' b z) :
    Flat 𝕜 φ' a l fun z => g z * f (k • z) := by
  induction h with
  | zero => simpa [Pi.zero_def] using zero
  | add _ _ a b => simpa [mul_add, Pi.add_def] using a.add b
  | @of b f m h e =>
    refine of m (i.mul (h.comp (Upper.isFn_pi_smul k))) fun z => ?_
    obtain ⟨𝕜', s, t⟩ := ((eventually_slice h (k • z) b).and (eventually_slice i z b)).exists
    have u : IsFn 𝕜' fun y : Hs => k b • y := by is_fn
    have v (y) : k • update z b y = update (k • z) b (k b • y) := by ext1 c; by_cases n : c = b <;> simp [n]
    have o (x : Hs) : taylorPoly (a b) x 0 = 0 := (isLinear_taylorPoly (Coef.eventually_has x).exists.choose_spec _).zero
    simp only [v]
    refine (taylorPoly_mul t (s.comp u) ..).symm.trans ?_
    erw [← taylorPoly_comp s u]
    rw [← q b m, e, Pi.zero_comp, o, mul_zero, o]

theorem mul (h : Flat 𝕜 φ a l f) (i : IsFn 𝕜 g) : Flat 𝕜 φ a l (f * g) := by simpa [mul_comm, Pi.mul_def] using h.subst (φ' := φ) i 1

theorem along (h : Flat 𝕜 φ a [b] f) (k : IsGraph 𝕜 b (φ b)) : taylorAlong (a b) b (φ b) f = 0 := by
  have t := isLinear_taylorAlong (a := b) k.1 (a b)
  induction h with
  | zero => exact t.zero
  | add h k a b => rw [t.add h.isFn k.isFn, a, b, add_zero]
  | of m _ e => exact (taylorAlong_eq_zero k.2).2 (List.mem_singleton.1 m ▸ e)

end Flat

section

variable (p : ∀ b, IsFn 𝕜 (φ b))
include p

theorem isLinear_coef : ∀ {l} (d : Idx a l), IsLinear 𝕜 (coef φ d)
  | [], _ => .id
  | b :: _, d => (isLinear_coef d.2).comp (isLinear_slope (p b) d.1)

omit [DecidableEq ι] in
theorem isFn_term : ∀ {l} (d : Idx a l), IsFn 𝕜 (term φ d)
  | [], _ => isFn_one
  | b :: _, d => (isFn_term d.2).mul (isFn_power (p b) d.1)

theorem isLinear_expand (a l) : IsLinear 𝕜 (expand φ a l) where
  isFn h := sum_induction _ (IsFn 𝕜) (fun _ _ => .add) isFn_zero fun d _ => ((isLinear_coef p d).isFn h).mul (isFn_term p d)
  add h k := by simp only [expand, (isLinear_coef p _).add h k, add_mul, sum_add_distrib]
  smul c h := by simp only [expand, (isLinear_coef p _).smul c h, smul_mul_assoc, smul_sum]

theorem flat_step (e : Free b (φ b)) (h : IsFn 𝕜 f) : Flat 𝕜 φ a [b] (expand φ a l f - expand φ a (l ++ [b]) f) := by
  induction l generalizing f with
  | nil =>
    have t := isLinear_taylorAlong (a := b) (p b) (a b)
    rw [expand_nil, show expand φ a ([] ++ [b]) f = taylorAlong (a b) b (φ b) f by ext; simp [expand_cons]; rfl]
    refine .of (.head _) (h.sub (t.isFn h)) ((taylorAlong_eq_zero e).1 ?_)
    rw [t.sub h (t.isFn h), taylorAlong_taylorAlong e, inf_idem, sub_self]
  | cons c l i =>
    simp only [List.cons_append, expand_cons, ← sum_sub_distrib, ← sub_mul]
    exact .sum fun e => (i (isFn_slope (p c) h e)).mul (isFn_power (p c) e)

theorem flat_sub (e : ∀ b ∈ l, Free b (φ b)) (h : IsFn 𝕜 f) : Flat 𝕜 φ a l (f - expand φ a l f) := by
  induction l using List.reverseRecOn with
  | nil => simpa using .zero
  | append_singleton l b i =>
    rw [← sub_add_sub_cancel _ (expand φ a l f)]
    exact .add ((i (by grind)).mono le_rfl (by simp)) ((flat_step p (e b (by simp)) h).mono le_rfl (by simp))

theorem Sorted.coef_eq_zero (s : Sorted φ l) (h : Flat 𝕜 φ a l f) (d : Idx a l) : coef φ d f = 0 := by
  induction h with
  | zero => exact (isLinear_coef p d).zero
  | add h k a b => rw [(isLinear_coef p d).add h.isFn k.isFn, a, b, add_zero]
  | @of c f m h e =>
    have G : IsGraph 𝕜 c (φ c) := ⟨p c, s.free m⟩
    induction s generalizing f with
    | nil => cases m
    | @cons b l _ k _ i =>
      obtain rfl | m := List.mem_cons.1 m
      · exact (congrArg _ (funext fun z => taylorPoly_eq_zero.1 (e z) _ d.1.2)).trans (isLinear_coef p d.2).zero
      have t := isLinear_slope (p b) d.1
      let Φ : Fn 𝕜 (ι → Hs) →+ Fn 𝕜 (ι → Hs) :=
        .mk' (fun f => ⟨_, mem_Fn.2 (t.isFn (mem_Fn.1 f.2))⟩) fun f g => Subtype.ext (t.add (mem_Fn.1 f.2) (mem_Fn.1 g.2))
      have := G.map_mem_mul (n := a c) (f := ⟨f, mem_Fn.2 h⟩) Φ (fun v f => Subtype.ext (slope_mul (g := (G.eqn v).1)
        (fun z y => by simp [IsGraph.eqn, (k c m).1, (k c m).2 z]) (mem_Fn.1 f.2) _)) (I := ⊤) (J := ⊤) (by simp)
      simp only [Ideal.mul_top, ← G.tay_eq_zero, Subtype.ext_iff] at this
      exact i _ m (t.isFn h) ((taylorAlong_eq_zero G.2).1 (this ((taylorAlong_eq_zero G.2).2 e)))

theorem Sorted.expand_eq_zero (s : Sorted φ l) (h : Flat 𝕜 φ a l f) : expand φ a l f = 0 := by simp [expand, s.coef_eq_zero p h]

theorem coef_le {Y : Set Hs} {R : ℕ} (r : Y ⊆ region Hs R) (c : ∀ y ∈ Y, ∀ z, spread y z = 1 → z ∈ Y) (m : ∀ b z, (∀ c, z c ∈ Y) → φ b z ∈ Y)
    {B : ℝ≥0} (h : IsFn 𝕜 f) (k : ∀ z : ι → Hs, (∀ c, z c ∈ Y) → ‖f z‖₊ ≤ B) (d : Idx a l) {z : ι → Hs} (y : ∀ c, z c ∈ Y) :
    ‖coef φ d f z‖₊ ≤ ℓ ^ (R * (l.map a).sum) * B := by
  induction l generalizing f B with
  | nil => simpa [coef] using k z y
  | cons b l i =>
    refine (i (B := ℓ ^ (R * a b) * B) (isFn_slope (p b) h d.1) (fun z y => ?_) d.2).trans_eq (by rw [List.map_cons, List.sum_cons]; ring)
    obtain ⟨_, s⟩ := (eventually_slice h z b).exists
    simpa [Upper.coef_outer fun _ : Unit => s, slope] using Upper.coef_le (B := B) (isFn_outer fun _ : Unit => s) (mem_region_pi.2 fun _ => r (m b z y))
      (fun x e => by simpa [outer] using k _ ((forall_update_iff z fun _ x => x ∈ Y).2 ⟨c _ (m b z y) _ (e ()), fun c _ => y c⟩)) fun _ => d.1

end

omit [DecidableEq ι] in
theorem term_le {R z} (r : z ∈ region (ι → Hs) R) (m : ∀ b, φ b z ∈ region Hs R) (d : Idx a l) : ‖term φ d z‖₊ ≤ ℓ ^ (R * (l.map a).sum) := by
  induction l with
  | nil => simp [term]
  | cons b l i =>
    rw [term, Pi.mul_apply, nnnorm_mul, List.map_cons, List.sum_cons, add_comm, mul_add, pow_add]
    refine mul_le_mul' (i _) (le_trans ?_ (pow_le_pow_right₀ one_lt_ell.le (Nat.mul_le_mul_left R d.1.2.le)))
    simp only [power, monomialAt, nnnorm_prod, nnnorm_pow, sub_eq_add_neg, pow_mul, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum]
    gcongr with v
    exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le ((mem_region_pi.1 r b).1 v) (by simpa using (m b).1 v))

theorem isOper_expand (p : ∀ b, IsFn 𝕜 (φ b)) (m : ∀ R b z, (∀ c, z c ∈ region Hs R) → φ b z ∈ region Hs R) {σ : Maass.Scale} {a : σ → ι → ℕ}
    (c : ∀ b, IsCount (a · b)) (l) : IsOper fun i => expand φ (a i) l := by
  refine ⟨⟨𝕜, .of_forall fun i _ k => isLinear_expand (fun b => (p b).mono k) ..⟩, fun R => ?_⟩
  obtain ⟨n, k⟩ : IsCount fun i => (l.map (a i)).sum := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons b l i => exact (c b).add i
  refine ⟨R, (2 * R * n : ℕ), k.mono fun i k 𝕜' f h z r => ?_⟩
  rw [expand, Finset.sum_apply]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => ?_
  grw [Pi.mul_apply, nnnorm_mul, term_le r (m R · z (mem_region_pi.1 r)), coef_le (B := 1) (fun b => (p b).mono le_sup_left) le_rfl
    (fun y r z e => mem_region_iff_height.2 (height_congr e ▸ mem_region_iff_height.1 r)) (m R) (h.1.mono le_sup_right)
    (fun z r => h.2 z (mem_region_pi.2 r)) d (mem_region_pi.1 r), mul_one, ← pow_add, size, ← Nat.cast_mul, NNReal.rpow_natCast]
  exact pow_le_pow_right₀ one_lt_ell.le (by linarith [Nat.mul_le_mul_left R k])

end SteinbergRankThree.Lam.Shear
