import Gln.GaussianModel.Ramanujan.Variety.Smooth.FrobeniusPowerBases
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees

noncomputable section

namespace RamanujanBound.Variety

open Filter

variable {k : Type} [Field k] {X : Variety k} {κ : Type} [Fintype κ] {Q : ℕ} {g a b : X.G} {s : X.A}

variable (X κ) in
structure RootFrame (Q : ℕ) (g a b : X.G) (s : X.A) where
  s_mem : s ∈ X.deg (a + b)
  v : κ → X.A
  θ : κ → X.A →+ X.A
  v_mem (α : κ) : v α ∈ X.deg (Q • a - g)
  θ_mul (α : κ) (y x : X.A) : θ α (y ^ Q * x) = y * θ α x
  θ_mem (α : κ) {l : X.G} {x : X.A} : x ∈ X.deg (Q • l - g) → θ α x ∈ X.deg (l + b)
  θ_zero (α : κ) {l : X.G} {x : X.A} : x ∈ X.deg l → (∀ e, Q • e - g ≠ l) → θ α x = 0
  sum_θ {l : X.G} {x : X.A} : x ∈ X.deg (Q • l - g) → ∑ α, θ α x ^ Q * v α = s ^ Q * x
  θ_self (α : κ) : θ α (v α) = s
  θ_ne {α β : κ} : α ≠ β → θ α (v β) = 0

def RootFrame.mul (F : X.RootFrame κ Q 0 a b s) {a' b' : X.G} {w w' t : X.A} (hw : w ∈ X.deg (Q • (a' - a) - g))
    (hw' : w' ∈ X.deg (Q • (b' - b) + g)) (ht : t * s ∈ X.deg (a' + b')) (e : w' * w = t ^ Q) : X.RootFrame κ Q g a' b' (t * s) :=
  haveI m {l x} (h : x ∈ X.deg (Q • l - g)) : w' * x ∈ X.deg (Q • (l + b' - b) - 0) := X.mul_mem hw' h (by module)
  { s_mem := ht
    v α := w * F.v α
    θ α := (F.θ α).comp (.mulLeft w')
    v_mem α := X.mul_mem hw (F.v_mem α) (by module)
    θ_mul α y x := by simp [mul_left_comm w', F.θ_mul]
    θ_mem α l x h := by simpa using F.θ_mem α (m h)
    θ_zero α l x h n := F.θ_zero α (X.mul_mem hw' h) fun e c => n (e + b - b') (by linear_combination (norm := module) c)
    sum_θ h := by simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, mul_left_comm _ w, ← Finset.mul_sum, F.sum_θ (m h), mul_pow, ← e]; ring
    θ_self α := by simp [← mul_assoc, e, F.θ_mul, F.θ_self]
    θ_ne h := by simp [← mul_assoc, e, F.θ_mul, F.θ_ne h] }

theorem Form.IsChart.exists_factors {z : X.Form} (h : z.IsChart) (t : X.Form) (g : X.G) :
    ∀ᶠ j : ℕ in atTop, ∃ w ∈ X.deg (j • (z * t).deg - g), ∃ w' ∈ X.deg (j • (z * t).deg + g), w' * w = (z * t).val ^ (2 * j) := by
  obtain ⟨n, u, hu, m, d⟩ := h.unit (-g)
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop m] with j l l'
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le l
  have hw : u * (z.val ^ i * t.val ^ (n + i)) ∈ X.deg ((n + i) • (z * t).deg - g) :=
    X.mul_mem hu (X.mul_mem (X.pow_mem z.mem _) (X.pow_mem t.mem _)) (by rw [Form.deg_mul]; module)
  obtain ⟨w', e⟩ : u * (z.val ^ i * t.val ^ (n + i)) ∣ (z * t).val ^ (2 * (n + i)) := by
    rw [two_mul, pow_add _ (n + i), Form.val_mul, mul_pow]
    exact mul_dvd_mul ((d.trans (pow_dvd_pow _ l')).mul_right _) (mul_dvd_mul_right (pow_dvd_pow _ (by simp)) _)
  refine ⟨_, hw, _, X.O.proj_mem _ w', (mul_comm ..).trans ((X.O.proj_add_smul hw _ w').symm.trans ?_)⟩
  rw [smul_eq_mul, ← e]
  exact X.O.proj_of_mem (by convert X.pow_mem (z * t).mem (2 * (n + i)) using 2; module)

variable [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] [X.Projective] [X.Integral]

omit [PerfectField k] [X.Projective] [X.Integral] in
theorem PBasis.rootFrame {d : ℕ} (B : X.PBasis p d) (n : ℕ) :
    Nonempty (X.RootFrame (Fin d → Fin (p ^ n)) (p ^ n) 0 (d • B.s.deg) (B.b • B.s.deg) (B.s.val ^ (B.b + d))) := by
  classical
  obtain ⟨π, h⟩ : ∃ π : X.A →+ X.A, ∀ {l x}, x ∈ X.deg l → π x = if ∃ e, p ^ n • e = l then x else 0 := by
    refine ⟨(DirectSum.toAddMonoid fun l => if ∃ e, p ^ n • e = l then (X.deg l).subtype.toAddMonoidHom else 0).comp
      (DirectSum.decomposeAddEquiv X.deg).toAddMonoidHom, fun h => ?_⟩
    simp [DirectSum.decompose_of_mem X.deg h]; split <;> rfl
  have same {l x} (m : x ∈ X.deg (p ^ n • l)) : π x = x := by simp [h m]
  refine ⟨by simpa [add_smul, add_comm] using X.pow_mem B.s.mem (B.b + d), B.s.monomial B.u, fun α => (B.θ α).comp π, by simp [B.monomial_mem],
    fun α y x => .trans (congrArg (B.θ α) ?_) (B.θ_mul ..), fun α l x m => ?_, fun α l x m e => ?_, fun m => ?_, fun α => ?_, fun e => ?_⟩
  · induction x using X.O.induction with
    | add _ _ a b => simp only [mul_add, map_add, a, b]
    | mem l x m =>
      induction y using X.O.induction with
      | add y z a b => rw [show (y + z) ^ p ^ n = y ^ p ^ n + z ^ p ^ n from map_add (frob X.A p n) y z]; simp only [add_mul, map_add, a, b]
      | mem g y m' =>
        rw [h (X.mul_mem (X.pow_mem m' _) m), h m, mul_ite, mul_zero]
        exact if_congr ((add_left_surjective g).exists.trans (by simp)) rfl rfl
  · rw [sub_zero] at m; simpa [same m] using B.θ_mem α m
  · simp only [sub_zero] at e; simp [h m, e]
  · rw [sub_zero] at m; simpa [same m] using B.sum_θ n m
  · simp [same (B.monomial_mem _), B.θ_monomial]
  · simp [same (B.monomial_mem _), B.θ_monomial, e]

variable (X κ) in
structure RootFrames (ι : Type) (I : Ideal X.A) (Q : ℕ) (g : X.G) where
  a : X.G
  s : ι → X.A
  covers : ∀ x ∈ X.zeros I, ∃ i, s i ∉ x.ideal
  frame (i : ι) : X.RootFrame κ Q g a a (s i)

variable (X) in
structure Frames (I : Ideal X.A) where
  ι : Type
  [fintype : Fintype ι]
  [dec : DecidableEq ι]
  a : X.G
  polarises : X.Polarises a
  s : ι → X.A
  level (n : ℕ) (g : X.G) : X.RootFrames (Fin X.dim → Fin (p ^ n)) ι I (p ^ n) g
  zero (n : ℕ) : (level n 0).a = a ∧ (level n 0).s = s
  eventually (g : X.G) : ∀ᶠ n in atTop, (level n g).a = a ∧ (level n g).s = s

attribute [instance] Frames.fintype Frames.dec

theorem exists_frames {I : Ideal X.A} (r : X.RegularAlong I) {h : X.G} (hh : X.Polarises h) : ∃ (F : X.Frames p I) (N : ℕ), F.a = N • h := by
  classical
  have (x : X.zeros I) : ∃ B : X.PBasis p X.dim, B.s.val ∉ x.1.ideal ∧ B.s.IsChart := by
    obtain ⟨d, B, n, c⟩ := x.1.exists_pBasis p (r x x.2)
    obtain rfl := B.eq_dim n
    exact ⟨B, n, c⟩
  choose B n c using this
  obtain ⟨S, hS⟩ := (TopologicalSpace.NoetherianSpace.isCompact (X.zeros I)).elim_finite_subcover (fun x => (B x).s.chart)
    (fun _ => Form.isOpen_chart _) fun x z => Set.mem_iUnion.2 ⟨⟨x, z⟩, n ⟨x, z⟩⟩
  have gen (e : ℕ) (x) := hh.ample.eventually_generated (-(e • (B x).s.deg))
  obtain ⟨N, pos, G⟩ := ((eventually_ne_atTop 0).and (eventually_all.2 fun x : S => (gen 1 x).and ((gen X.dim x).and (gen (B x).b x)))).exists
  have (x : X.zeros I) : ∃ z t : X.Form, z.IsChart ∧ (z * t).deg = N • h ∧ ∃ s, (z * t).val ∉ x.1.ideal ∧ s ∉ x.1.ideal ∧
      ∀ n, Nonempty (X.RootFrame (Fin X.dim → Fin (p ^ n)) (p ^ n) 0 (N • h) (N • h) s) := by
    obtain ⟨y, m, o⟩ := Set.mem_iUnion₂.1 (hS x.2)
    obtain ⟨t, ht, nt⟩ := (G ⟨y, m⟩).1 x
    obtain ⟨u, hu, nu⟩ := (G ⟨y, m⟩).2.1 x
    obtain ⟨v, hv, nv⟩ := (G ⟨y, m⟩).2.2 x
    have P := x.1.isPrime
    exact ⟨_, ⟨_, t, ht⟩, c y, by simp, _, P.mul_notMem o nt, P.mul_notMem (P.mul_notMem nv nu) (mt (P.mem_of_pow_mem _) o), fun n =>
      ((B y).rootFrame p n).map fun F => F.mul (by simpa [neg_add_eq_sub] using X.pow_mem hu (p ^ n))
        (by simpa [neg_add_eq_sub] using X.pow_mem hv (p ^ n)) (X.mul_mem (X.mul_mem hv hu) F.s_mem) (mul_pow v u _).symm⟩
  choose z t c d s nz ns F using this
  obtain ⟨T, hT⟩ := (TopologicalSpace.NoetherianSpace.isCompact (X.zeros I)).elim_finite_subcover
    (fun x => (z x * t x).chart ∩ (Form.mk _ _ (F x 0).some.s_mem).chart) (fun _ => (Form.isOpen_chart _).inter (Form.isOpen_chart _))
    fun x m => Set.mem_iUnion.2 ⟨⟨x, m⟩, nz ⟨x, m⟩, ns ⟨x, m⟩⟩
  let Works (n g) (m : ℕ) := ∀ x : T, ∃ w ∈ X.deg ((p ^ n * m) • N • h - g), ∃ w' ∈ X.deg ((p ^ n * m) • N • h + g),
    w' * w = (z x * t x).val ^ (2 * (p ^ n * m))
  have make {n g m} (W : Works n g m) : ∃ L : X.RootFrames (Fin X.dim → Fin (p ^ n)) T I (p ^ n) g,
      L.a = ((m + 1) * N) • h ∧ L.s = fun x : T => (z x * t x).val ^ (2 * m) * s x := by
    choose w hw w' hw' e using W
    refine ⟨⟨((m + 1) * N) • h, fun x => (z x * t x).val ^ (2 * m) * s x, fun x o => ?_, fun x => (F x n).some.mul (w := w x) (w' := w' x)
      (by convert hw x using 2; module) (by convert hw' x using 2; module)
      (X.mul_mem (X.pow_mem (z x * t x).mem _) (F x 0).some.s_mem (by rw [d]; module)) (by rw [e]; ring)⟩, rfl, rfl⟩
    obtain ⟨y, m, a, b⟩ := Set.mem_iUnion₂.1 (hT o)
    exact ⟨⟨y, m⟩, x.isPrime.mul_notMem (mt (x.isPrime.mem_of_pow_mem _) a) b⟩
  have lt (n : ℕ) : n < p ^ n := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have large (g) : ∃ j, ∀ n m, j ≤ p ^ n * m → Works n g m :=
    (eventually_all.2 fun x : T => (c x).exists_factors (t x) g).exists_forall_of_atTop.imp fun j H n m l x => d x ▸ H _ l x
  have (n : ℕ) (g : X.G) : ∃ L : X.RootFrames (Fin X.dim → Fin (p ^ n)) T I (p ^ n) g,
      Works n g 1 → L.a = (2 * N) • h ∧ L.s = fun x : T => (z x * t x).val ^ 2 * s x := by
    by_cases W : Works n g 1
    · exact (make W).imp fun _ e _ => e
    · obtain ⟨j, H⟩ := large g
      exact ⟨(make (H n j (Nat.le_mul_of_pos_left _ (lt n).pos))).choose, fun w => (W w).elim⟩
  choose L hL using this
  refine ⟨⟨T, _, hh.nsmul (n := 2 * N) (by omega), _, L, fun n => hL n 0 fun x => ?_, fun g => ?_⟩, _, rfl⟩
  · have := d x ▸ X.pow_mem (z x * t x).mem (p ^ n * 1)
    exact ⟨_, by rwa [sub_zero], _, by rwa [add_zero], by ring⟩
  · obtain ⟨j, H⟩ := large g
    exact (eventually_ge_atTop j).mono fun n l => hL n g (H n 1 (by have := lt n; omega))

end RamanujanBound.Variety
