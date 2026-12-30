import Gln.GaussianModel.Varieties.Contraction.Rounding.FreeSheaves
import Gln.GaussianModel.Varieties.Contraction.Kernel

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Contract
open Filter Module RamanujanBound Function Finset Local

variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] {S : Blocks}

section
variable {B : G.I → Type} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] {𝓑 : Bounds A B} {H K : ∀ i, Submodule A (B i)}

variable (H) in
def Large (k : ∀ i, G.Ω i → G.Ω i → B i) : Prop := ∃ (𝔣 : G.Frame) (_ : G.Has 𝔣) (m : _), Entries H m ∧ 𝔣.ker m = k

theorem Entries.large {𝔣 : G.Frame} [G.Has 𝔣] {m : 𝔣.Mat B} (h : Entries H m) : Large H (𝔣.ker m) := ⟨_, ‹_›, m, h, rfl⟩

theorem Local.Mod.act_congr (M : G.Mod Λ 𝓑) {𝔣 : G.Frame} [G.Has 𝔣] {m n : 𝔣.Mat B} (a : 𝓑.Adm H) (b : 𝓑.Adm K) (h : Entries H m) (k : Entries K n)
    (e : ∀ᶠ i in G.filter, m i = n i) : M.act (𝔣.ker m) = M.act (𝔣.ker n) := by
  classical
  have one := M.act_scalar (𝔣 := 𝔣) fun i => if m i = n i then 1 else 0
  rw [G.mat_congr 𝔣 (m := fun i => if m i = n i then 1 else 0) (n := 1) (e.mono fun _ e => if_pos e), map_one, map_one] at one
  rw [← one_mul (M.act _), ← one_mul (M.act (𝔣.ker n)), ← one, ← M.act_mul 𝓑.one a (.scalar _) h, ← M.act_mul 𝓑.one b (.scalar _) k]
  congr 2; ext1 i; by_cases e : m i = n i <;> simp [e]

end

variable (X : Variety A) [e : Embedded X S]

theorem exists_sum_axes (w : S.ι → ℕ) {g : S.ι → ℤ} (l : ∀ k, Fintype.card (S.factor k).Var * w k ≤ g k) {f} (m : f ∈ X.deg (e.degree g)) :
    ∃ h : _ → X.A, (∀ j, h j ∈ X.deg (e.degree g - e.unit w)) ∧ ∑ j, (e.axes w).val j * h j = f := by
  rw [e.deg_eq] at m
  obtain ⟨f, m, rfl⟩ := m
  rw [f.as_sum, map_sum]
  refine sum_induction _ (fun f => ∃ h : _ → X.A, (∀ j, h j ∈ X.deg (e.degree g - e.unit w)) ∧ ∑ j, (e.axes w).val j * h j = f)
    (fun _ _ ⟨h, a, b⟩ ⟨k, c, d⟩ => ⟨h + k, fun j => add_mem (a j) (c j), by simp [mul_add, sum_add_distrib, b, d]⟩) ⟨0, by simp⟩ fun p n => ?_
  replace n := m (MvPolynomial.mem_support_iff.1 n)
  have wt (p : S.Var →₀ ℕ) k : Finsupp.weight (fun s : S.Var => (Pi.single s.1 1 : S.ι → ℤ)) p k = ∑ j, (p ⟨k, j⟩ : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sigma, Pi.single_apply]
    exact (Fintype.sum_eq_single k fun x n => by simp [n.symm]).trans (by simp)
  choose x _ le using fun k => exists_le_of_sum_le (f := fun _ => (w k : ℤ)) (g := fun j => p ⟨k, j⟩) univ_nonempty (by rw [← wt, n]; simpa using l k)
  obtain ⟨j, rfl⟩ := S.axis_surjective x
  obtain ⟨q, rfl⟩ := le_iff_exists_add.1 (show ∑ k, .single ⟨k, S.axis j k⟩ (w k) ≤ p from fun ⟨k, x⟩ => by
    rw [Finsupp.finsetSum_apply, sum_eq_single k (by simp +contextual) (by simp), Finsupp.single_apply]; have := le k; split <;> grind)
  refine ⟨Pi.single j (e.reduce (.monomial q (f.coeff (∑ k, .single ⟨k, S.axis j k⟩ (w k) + q)))), fun i => ?_, ?_⟩
  · rw [Pi.single_apply, Embedded.unit, ← map_sub]; split
    · exact (e.deg_eq _).ge ⟨_, MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (by ext; simp [← n, Finsupp.weight_single, Pi.single_apply]), rfl⟩
    · exact zero_mem _
  · rw [Fintype.sum_eq_single j (by simp +contextual), Pi.single_eq_same]
    exact (map_mul e.reduce ..).symm.trans (congrArg e.reduce (by simp [Blocks.axes, MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.monomial_sum_one]))

theorem axes_add (u w : S.ι → ℕ) (j) : (e.axes (u + w)).val j = (e.axes u).val j * (e.axes w).val j := by simp [Embedded.axes, Blocks.axes, pow_add, prod_mul_distrib]

namespace Layout
variable (L : Layout S G)

class Divisible : Prop where
  out : ∀ m > 0, ∀ᶠ i in G.filter, ∀ k, m ∣ L.u i k

theorem eventually_ceil [h : L.Divisible] (c : ℚ) : ∀ᶠ i in G.filter, ∀ k, ⌈c * L.u i k⌉ = c * L.u i k := (h.out _ c.den_pos).mono fun i h k => by
  obtain ⟨n, q⟩ := h k
  rw [q, Nat.cast_mul, ← mul_assoc, c.mul_den_eq_num]; exact mod_cast Int.ceil_intCast (R := ℚ) (c.num * n)

abbrev Gen := G.O ⊕ {k // ∃ H, (e.bounds L.u).Adm H ∧ Large H k}

variable {X L} in
def free (M : G.Mod Λ (e.bounds L.u)) : FreeRing (L.Gen X) →+* End Λ M := FreeRing.lift (Sum.elim M.op (M.act ·.1))

def relations : RingCon (FreeRing (L.Gen X)) where
  r x y := ∀ (Λ : Type) [Ring Λ] (M : G.Mod Λ _), free M x = free M y
  iseqv := ⟨fun _ _ _ _ => rfl, fun h _ _ _ => (h ..).symm, fun h k _ _ _ => (h ..).trans (k ..)⟩
  add' h k Λ _ M := by simp [h Λ M, k Λ M]
  mul' h k Λ _ M := by simp [h Λ M, k Λ M]

def Ops : Type := (L.relations X).Quotient deriving Ring

variable {X L} (M : G.Mod Λ (e.bounds L.u)) {x y : L.Ops X} {H : G.I → Submodule A X.A} {k : ∀ i, G.Ω i → G.Ω i → X.A} {a b c d : ℚ}

def rep : L.Ops X →+* End Λ M := (L.relations X).lift (free M) fun _ _ h => h Λ M

theorem Ops.ext : (∀ {Λ : Type} [Ring Λ] (M : G.Mod Λ _), rep M x = rep M y) → x = y := Quotient.inductionOn₂ x y fun _ _ h => Quotient.sound @h

variable (X L) in
def ofGen (g : L.Gen X) : L.Ops X := (L.relations X).mk' (.of g)

@[simp] theorem rep_ofGen (g : L.Gen X) : rep M (L.ofGen X g) = Sum.elim M.op (fun k : Subtype _ => M.act k.1) g := FreeRing.lift_of ..

variable (X L) in
def ofOp : G.O →+* L.Ops X := .mk' ⟨⟨(L.ofGen X <| .inl ·), Ops.ext (by simp)⟩, fun _ _ => Ops.ext (by simp)⟩ fun _ _ => Ops.ext (by simp)

open Classical in
variable (X L k) in
def gen : L.Ops X := if h : _ then L.ofGen X (.inr ⟨k, h⟩) else 0

@[simp] theorem rep_op (o) : rep M (L.ofOp X o) = M.op o := rep_ofGen ..
theorem rep_gen (a : (e.bounds L.u).Adm H) (h : Large H k) : rep M (L.gen X k) = M.act k := by rw [gen, dif_pos ⟨H, a, h⟩, rep_ofGen]; rfl

@[elab_as_elim] theorem Ops.induction {P : L.Ops X → Prop} (x) (op : ∀ o, P (L.ofOp X o)) (gen : ∀ H k, (e.bounds L.u).Adm H → Large H k → P (L.gen X k))
    (add : ∀ x y, P x → P y → P (x + y)) (mul : ∀ x y, P x → P y → P (x * y)) : P x := Quotient.inductionOn x fun x =>
  FreeRing.induction_on (motive := (P <| (L.relations X).mk' ·)) x (show P (-1) by simpa using op (-1))
    (Sum.rec op fun k => k.2.elim fun _ h => by simpa only [Layout.gen, dif_pos k.2] using! gen _ _ h.1 h.2) (fun _ _ => add _ _) fun _ _ => mul _ _

theorem Ops.central (op : ∀ {Λ : Type} [Ring Λ] (M : G.Mod Λ _) o, Commute (rep M x) (M.op o))
    (act : ∀ {Λ : Type} [Ring Λ] (M : G.Mod Λ _) {𝔣 : G.Frame} [G.Has 𝔣] {H m}, (e.bounds L.u).Adm H → Entries H m → Commute (rep M x) (M.act (𝔣.ker m))) (y) : Commute x y :=
  Ops.induction y (fun o => Ops.ext fun M => by simpa using! op M o)
    (fun _ _ a l => Ops.ext fun M => by simp only [map_mul, rep_gen M a l]; obtain ⟨_, _, _, h, rfl⟩ := l; exact act M a h) (fun _ _ => .add_right) fun _ _ => .mul_right

theorem central_op (z : G.O) [h : Central z] : ∀ y, Commute (L.ofOp X z) y := Ops.central (fun M o => rep_op M z ▸ (h.comm o).map M.op)
  fun M 𝔣 _ _ _ a k => by rw [rep_op, ← h.shift 𝔣]; exact .symm (LinearMap.ext (M.act_shift a k z))

instance (c : Qbar) : Central (algebraMap _ G.O c) := ⟨Algebra.commutes c, by simp, by simp⟩

instance : Algebra ℚ (L.Ops X) := ((L.ofOp X).comp ((algebraMap Qbar _).comp (algebraMap ..))).toAlgebra' fun _ => central_op (algebraMap Qbar _ _)

variable (X L) in
abbrev self : G.Mod (L.Ops X)ᵐᵒᵖ (e.bounds L.u) where
  carrier := L.Ops X
  op := (toModuleEnd _ (L.Ops X)).comp (L.ofOp X)
  act k := toModuleEnd _ _ (L.gen X k)
  act_add {_ _ _ m n} a h k := .trans (congrArg _ (Ops.ext fun M => by
    simp only [map_add, rep_gen M a, h.large, k.large, Entries.large (m := m + n) fun i p q => add_mem (h i p q) (k i p q), M.act_add a h k])) (map_add ..)
  act_mul a b h k := .trans (congrArg _ (Ops.ext fun M => by
    rw [map_mul, rep_gen M a h.large, rep_gen M b k.large, rep_gen M (Bounds.mul _ a b) (h.mul k).large, M.act_mul a b h k])) (map_mul ..)
  act_scalar m := congrArg (toModuleEnd _ (L.Ops X)) (Ops.ext fun M => by rw [rep_gen M (Bounds.one _) (Entries.scalar m).large, M.act_scalar, rep_op])
  act_shift a h _ := Commute.left_comm (S := L.Ops X) (Ops.ext fun M => by simp only [map_mul, rep_gen M a h.large, rep_op]; exact LinearMap.ext (M.act_shift a h _))

theorem rep_self (x) : rep (L.self X) x = toModuleEnd _ _ x :=
  Ops.induction x (rep_op _) (fun _ _ => rep_gen _) (fun _ _ a b => by rw [map_add, map_add, a, b]) fun _ _ a b => by rw [map_mul, map_mul, a, b]

inductive Ops.Deg : ℚ → L.Ops X → Prop
  | op (o) : Deg 0 (L.ofOp X o)
  | gen : ∀ {c d k}, Large (L.between X c d) k → Deg (d - c) (L.gen X k)
  | add : ∀ {a x y}, Deg a x → Deg a y → Deg a (x + y)
  | mul : ∀ {a b x y}, Deg a x → Deg b y → Deg (a + b) (y * x)

theorem gen_zero (𝔣 : G.Frame) [G.Has 𝔣] : L.gen X (𝔣.ker 0) = 0 :=
  Ops.ext fun M => by rw [rep_gen M (Bounds.one _) (Entries.large (m := 0) fun _ _ _ => zero_mem _), M.act_zero, map_zero]

variable (X L a) in
def deg : Submodule ℚ (L.Ops X) where
  carrier := {x | x.Deg a}
  add_mem' := .add
  zero_mem' := by simpa [gen_zero] using Ops.Deg.gen (L := L) (X := X) (c := 0) (d := a) (Entries.large (𝔣 := .one) (m := 0) fun _ _ _ => zero_mem _)
  smul_mem' _ _ h := add_zero a ▸ h.mul (.op _)

variable [L.Divisible]

theorem exists_gen {𝔣 : G.Frame} [G.Has 𝔣] {m : 𝔣.Mat _} (a : (e.bounds L.u).Adm H) (h : Entries H m) (l : ∀ᶠ i in G.filter, H i ≤ L.between X c d i) :
    ∃ k, Large (L.between X c d) k ∧ L.gen X k = L.gen X (𝔣.ker m) := by
  classical
  have k : Entries (L.between X c d) fun i => if H i ≤ L.between X c d i then m i else 0 := fun i p q => by beta_reduce; split; exacts [‹H i ≤ _› (h i p q), zero_mem _]
  exact ⟨_, k.large, Ops.ext fun M => by
    rw [rep_gen M a h.large, rep_gen M (L.adm_between ..) k.large, M.act_congr (L.adm_between ..) a k h (l.mono fun _ l => if_pos l)]⟩

@[elab_as_elim] theorem deg_induction {P : ∀ c d x, x ∈ L.deg X (d - c) → Prop} (op : ∀ c o h, P c c (L.ofOp X o) h) (gen : ∀ c d k (l : Large (L.between X c d) k), P c d _ (.gen l))
    (add : ∀ c d x y h k, P c d x h → P c d y k → P c d _ (add_mem h k)) (mul : ∀ b c d x y h k l, P b c x h → P c d y k → P b d (y * x) l) (h) : P c d x h := by
  suffices ∀ a, x.Deg a → ∀ c d h, a = d - c → P c d x h from this _ h c d h rfl
  clear h; intro a m
  induction m with
  | op o => intro c d h q; obtain rfl := sub_eq_zero.1 q.symm; apply op
  | @gen a b k l =>
    intro c d h q
    obtain ⟨_, _, m, l, rfl⟩ := l
    obtain ⟨k, l, r⟩ := exists_gen (c := c) (d := d) (L.adm_between X a b) l <| by
      filter_upwards [L.eventually_ceil a, L.eventually_ceil b, L.eventually_ceil c, L.eventually_ceil d] with i a b c d
      exact (congrArg (X.deg <| e.degree ·) (funext fun k => by qify; rw [a, b, c, d, ← sub_mul, q, sub_mul])).le
    simpa only [r] using gen c d k l
  | add a b i j => rintro c d h rfl; exact add _ _ _ _ a b (i _ _ _ rfl) (j _ _ _ rfl)
  | @mul a b x y m n i j =>
    intro c d h q
    have : b = d - (c + a) := by linarith
    exact mul c (c + a) d x y (by rwa [add_sub_cancel_left]) (this ▸ n) h (i _ _ _ (by ring)) (j _ _ _ this)

variable (X L) in
def root (j : Fin (S.width + 1)) (q : ℚ≥0) : L.Ops X := L.gen X ((.one : G.Frame).ker fun i => .diagonal fun _ => (e.axes fun k => ⌈(q * L.u i k : ℚ)⌉₊).val j)

theorem root_mem (j) (q : ℚ≥0) (i) : (e.axes fun k => ⌈(q * L.u i k : ℚ)⌉₊).val j ∈ L.between X 0 q i := by
  refine (congrArg (X.deg <| e.degree ·) (funext fun k => ?_)).le ((e.axes _).mem j)
  rw [Int.natCast_ceil_eq_ceil (by positivity)]; simp

theorem rep_root (j q) : rep M (L.root X j q) = M.smul fun i => (e.axes fun k => ⌈(q * L.u i k : ℚ)⌉₊).val j := rep_gen M (L.adm_between ..) (Entries.diagonal (root_mem j q)).large

theorem central_root (j q) : ∀ y, Commute (L.root X j q) y := Ops.central (fun M o => rep_root M j q ▸ LinearMap.ext (M.smul_op (L.adm_between ..) (root_mem j q) o))
  fun M _ _ _ _ a k => rep_root M j q ▸ M.smul_act (L.adm_between ..) a (root_mem j q) k fun _ _ _ => .all ..

theorem root_zero (j) : L.root X j 0 = 1 := Ops.ext fun M => by rw [rep_root, map_one, ← M.smul_one]; simp [Embedded.axes, Blocks.axes, Pi.one_def]

theorem root_add (j p q) : L.root X j (p + q) = L.root X j p * L.root X j q := Ops.ext fun M => by
  simp only [map_mul, rep_root]
  rw [← M.smul_mul (L.adm_between ..) (L.adm_between ..) (root_mem j p) (root_mem j q)]
  refine M.act_congr (L.adm_between ..) (Bounds.mul _ (L.adm_between X 0 p) (L.adm_between X 0 q)) (.diagonal (root_mem j _))
    (.diagonal fun i => Submodule.mul_mem_mul (root_mem j p i) (root_mem j q i)) ((L.eventually_ceil q).mono fun i h => ?_)
  rw [Pi.mul_apply, ← axes_add]; congr! with _ k
  rw [NNRat.cast_add, add_mul, ← h, ← natCast_ceil_eq_intCast_ceil (by positivity), Nat.ceil_add_natCast (by positivity)]; rfl

variable (X L) in
def roots (m : Fin (S.width + 1) → ℚ≥0) : Subring.center (L.Ops X) := ∏ j, ⟨_, Subring.mem_center_iff.2 fun y => (central_root j (m j) y).symm⟩

theorem roots_add (m n) : L.roots X (m + n) = L.roots X m * L.roots X n := (prod_congr rfl fun _ _ => Subtype.ext (root_add ..)).trans prod_mul_distrib

theorem roots_single (j q) : L.roots X (Pi.single j q) = L.root X j q := by
  rw [roots, Fintype.prod_eq_single j fun i n => Subtype.ext (by simp [n, root_zero])]; simp

theorem roots_zero : (L.roots X 0).1 = 1 := by rw [← Pi.single_zero 0, roots_single, root_zero]

theorem narrow (h : x.Deg a) : ∀ δ > 0, x ∈ AddSubgroup.closure {h : L.Ops X | ∃ (m : _ → ℚ≥0) (b : ℚ), b ≤ δ ∧ b + ∑ j, (m j : ℚ≥0) = a ∧ ∃ g ∈ L.deg X b, L.roots X m * g = h} := by
  let N δ a := AddSubgroup.closure {h : L.Ops X | ∃ (m : _ → ℚ≥0) (b : ℚ), b ≤ δ ∧ b + ∑ j, (m j : ℚ≥0) = a ∧ ∃ g ∈ L.deg X b, L.roots X m * g = h}
  have low {δ a x} (h : x ∈ L.deg X a) (l : a ≤ δ) : x ∈ N δ a := AddSubgroup.subset_closure ⟨0, a, l, by simp, x, h, by rw [roots_zero, one_mul]⟩
  have mul {δ ε a b x y} (h : x ∈ N δ a) (k : y ∈ N ε b) : y * x ∈ N (δ + ε) (a + b) := by
    refine (AddSubgroup.closure_le (.comap (.mulLeft y) (N (δ + ε) (a + b)))).2
      (fun x h => (AddSubgroup.closure_le (.comap (.mulRight x) (N (δ + ε) (a + b)))).2 (fun y k => ?_) k) h
    obtain ⟨m, a, l, rfl, x, hx, rfl⟩ := h
    obtain ⟨n, b, l', rfl, y, hy, rfl⟩ := k
    exact AddSubgroup.subset_closure ⟨n + m, _, add_le_add l l', by simp [sum_add_distrib]; ring, _, Ops.Deg.mul hx hy, by
      rw [roots_add]; exact Commute.mul_mul_mul_comm ((L.roots X m).2.comm y) ..⟩
  induction h with intro δ p
  | op o => exact low (.op o) p.le
  | add _ _ i j => exact add_mem (i δ p) (j δ p)
  | mul _ _ i j => exact add_halves δ ▸ mul (i _ (half_pos p)) (j _ (half_pos p))
  | @gen c d k l =>
    obtain ⟨n, n0, le⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k => eventually_ge_atTop (Fintype.card (S.factor k).Var : ℚ))).exists
    obtain ⟨q, eq⟩ : ∃ q : ℚ≥0, δ / n = q := ⟨⟨_, (div_pos p n0).le⟩, rfl⟩
    obtain ⟨r, lt⟩ := Archimedean.arch (d - c) (eq ▸ div_pos p n0)
    induction r generalizing d k with
    | zero => exact low (.gen l) (lt.trans (by simpa using p.le))
    | succ r ih =>
      obtain big | big := le_total (d - c) δ
      · exact low (.gen l) big
      obtain ⟨𝔣, _, m, l, rfl⟩ := l
      have ev : ∀ᶠ i in G.filter, ∃ h : _ → _ → _ → L.between X c (d - q) i, ∀ x y, ∑ j, (e.axes fun k => ⌈(q * L.u i k : ℚ)⌉₊).val j * h x y j = m i x y := by
        filter_upwards [L.eventually_ceil q, L.eventually_ceil (d - q), L.eventually_ceil c, L.eventually_ceil d] with i a b c d
        replace a k := (natCast_ceil_eq_intCast_ceil (by positivity)).trans (a k)
        choose h mem sum using fun x y => exists_sum_axes X (fun k => ⌈(q * L.u i k : ℚ)⌉₊) (fun k => by
          qify; grw [a, c, d, ← sub_mul, ← big, le, ← eq, ← mul_assoc, mul_div_cancel₀ _ n0.ne']) (l i x y)
        exact ⟨fun x y j => ⟨h x y j, (congrArg X.deg (by
          rw [Embedded.unit, ← map_sub]; congr 1; ext k; rw [Pi.sub_apply]; qify; rw [a, b, d]; ring)).le (mem x y j)⟩, sum⟩
      obtain ⟨h, sum⟩ := skolem.1 ev
      have en j : Entries (𝔣 := 𝔣) (L.between X c (d - q)) fun i => .of (h i · · j) := fun _ _ _ => Subtype.prop _
      have dg j := Entries.diagonal (𝔣 := 𝔣) (root_mem (L := L) (X := X) j q)
      have ad := Bounds.mul _ (L.adm_between X 0 q) (L.adm_between X c (d - q))
      have := sum_mem fun j (_ : j ∈ univ) => mul (ih (en j).large (by rw [succ_nsmul] at lt; linarith))
        (show L.root X j q ∈ N 0 q from AddSubgroup.subset_closure ⟨Pi.single j q, 0, le_rfl, by simp, _, .op 1, by simp [roots_single]⟩)
      rw [add_zero, sub_right_comm, sub_add_cancel] at this
      refine Set.mem_of_eq_of_mem (Ops.ext fun M => ?_) this
      simp only [map_sum, map_mul, rep_root, M.smul_eq 𝔣, rep_gen M (L.adm_between ..) (en _).large, ← M.act_mul (L.adm_between ..) (L.adm_between ..) (dg _) (en _)]
      rw [rep_gen M (L.adm_between ..) l.large, ← M.act_sum _ ad fun j => (dg j).mul (en j)]
      exact M.act_congr (L.adm_between ..) ad l (.sum _ fun j => (dg j).mul (en j)) (sum.mono fun i s => by ext; simp [← s, Matrix.sum_apply])

variable [Nonempty S.ι]

theorem eq_zero_of_neg (h : x ∈ L.deg X (d - c)) : d < c → x = 0 := by
  refine deg_induction (P := fun c d x _ => d < c → x = 0) (by simp) ?_ (by simp +contextual) (fun b c d x y _ _ _ i j l => (l.gt_or_lt c).elim (by simp [j ·]) (by simp [i ·])) h
  rintro c d _ ⟨𝔣, _, m, h, rfl⟩ l
  refine Ops.ext fun M => (rep_gen M (L.adm_between ..) h.large).trans ((M.act_congr (n := 0) (L.adm_between ..) (Bounds.one _) h (fun _ _ _ => zero_mem _) ?_).trans (by simp))
  filter_upwards [L.eventually_ceil c, L.eventually_ceil d] with i c d
  obtain ⟨k⟩ : Nonempty S.ι := inferInstance
  ext x y
  obtain ⟨f, m, q⟩ := (e.deg_eq _).le (h i x y)
  rw [← q, show f = 0 from MvPolynomial.ext _ _ fun p => by_contra fun n => (congrFun (m n) k).not_gt (.trans_le (b := 0) ?_ ?_), map_zero]; rfl
  · qify; rw [c, d, sub_neg]; exact mul_lt_mul_of_pos_right l (mod_cast L.pos i k)
  · simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]; positivity

variable (X L) in
def toric : Toric S.width (L.Ops X) where
  deg := L.deg X
  mul_mem := .mul
  x m := L.roots X m
  x_zero := roots_zero
  x_add _ _ := congrArg _ (roots_add ..)
  x_mem m := by
    unfold roots
    induction (univ : Finset (Fin (S.width + 1))) using Finset.cons_induction with
    | empty => simpa using! Ops.Deg.op (L := L) (X := X) 1
    | cons j _ _ h =>
      have := Ops.Deg.mul h (.gen (Entries.diagonal (𝔣 := .one) (root_mem j (m j))).large)
      rw [sub_zero, add_comm] at this; rw [sum_cons, prod_cons]; exact this
  central m := (L.roots X m).2.comm
  narrow _ δ p _ h := by
    refine (AddSubgroup.closure_le _).2 ?_ (narrow h δ p)
    rintro _ ⟨m, b, l, q, g, k, r⟩
    obtain p | n := le_or_gt 0 b
    exacts [AddSubgroup.subset_closure ⟨m, b, (abs_of_nonneg p).trans_le l, q, g, k, r⟩, by simp [← r, eq_zero_of_neg ((sub_zero b).symm ▸ k) n]]

theorem toric_axis (j) : (L.toric X).x (Pi.single j 1) = L.root X j 1 := roots_single j 1

end Layout
end GaussianVarieties.Contract
