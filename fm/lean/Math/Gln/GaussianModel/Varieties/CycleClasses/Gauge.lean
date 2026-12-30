import Gln.GaussianModel.Varieties.CycleClasses.NearlyRegularClass
import Gln.GaussianModel.Varieties.CycleClasses.Ring

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory Family Finset
open Fintype (card)

variable {F R : Type} {J : Type*} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S] (γ : Germs F R)
  {o b : Order J} {f : J → ℕ} {g : ℤ}

def Order.span (a : ℕ → J → ℝ) (p : ∀ j x, 0 ≤ a j x) : Order J where
  toFun h := ∃ L, ∃ C ≥ 0, ∀ x, h x ≤ C * ∑ j ∈ range L, a j x
  zero := ⟨0, 0, by simp⟩
  add := fun ⟨L, C, C0, h⟩ ⟨L', D, D0, k⟩ => ⟨L + L', C + D, by positivity, fun x => (add_le_add (h x) (k x)).trans (by rw [add_mul]; gcongr <;> simp [p])⟩
  mul {_ D} D0 := fun ⟨L, C, C0, h⟩ => ⟨L, D * C, by positivity, fun x => (mul_le_mul_of_nonneg_left (h x) D0).trans_eq (mul_assoc ..).symm⟩
  le := fun ⟨L, C, C0, h⟩ l => ⟨L, C, C0, fun x => (l x).trans (h x)⟩

theorem Order.span_mem {a : ℕ → J → ℝ} (p j) : span a p (a j) :=
  ⟨j + 1, 1, zero_le_one, fun x => by simpa using single_le_sum (f := (a · x)) (fun _ _ => p ..) (self_mem_range_succ j)⟩

theorem Order.span_le {a : ℕ → J → ℝ} {p h} (l : ∀ j, o (a j)) : span a p h → o h := fun ⟨_, _, C0, k⟩ => o.le (o.mul C0 (o.sum _ fun j _ => l j)) k

def Order.inter {T : Sort*} (o : T → Order J) : Order J :=
  ⟨fun h => ∀ t, o t h, fun t => (o t).zero, fun a b t => (o t).add (a t) (b t), fun p a t => (o t).mul p (a t), fun a l t => (o t).le (a t) l⟩

variable (f b o) in
def Absorbs : Prop := ∀ ⦃η : ℕ → ℝ⦄ ⦃h⦄, Tendsto η γ.filter (𝓝 0) → 0 ≤ η → b h → o fun x => η (f x) * h x

variable (X f) in
abbrev axesAt := ((γ.stages S).comap f).axes X

namespace Family
variable {σ : Type} [Fintype σ] [LinearOrder σ] (o) (x : J → X.System σ) (g) (M : Family X R J)

def SmallFrom : Prop := ∀ j ≥ g, o fun i => dim (M i) (j • (x i).deg)

def RegularFrom : Prop := ∀ j ≥ g, o fun i => defect (M i) (x i).form (j • (x i).deg)

def Fills (B : Family X R J) : Prop := ∃ C : Family X R J, (∀ i, Seq (M i) (B i) (C i)) ∧ C.SmallFrom o g x

variable {o x g M} {B : Family X R J}

omit e in
theorem SmallFrom.regular (h : M.SmallFrom o g x) : M.RegularFrom o g x := fun j l =>
  o.le (o.sum univ fun (T : Finset σ) _ => h (j + #T) (by omega)) fun _ => (defect_le ..).trans (by simp [System.form, add_smul])

omit e [Fintype σ] [LinearOrder σ] in
theorem fills_of (u : ∀ i, ∃ u : M i ⟶ B i, Injective u.hom) (d : ∀ j ≥ g, o fun i => dim (B i) (j • (x i).deg) - dim (M i) (j • (x i).deg)) : Fills o g x M B := by
  choose u h using u
  have t (i) : Seq (M i) (B i) (Rep.coker (u i)) := ⟨u i, Rep.toCoker _, h i, LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩
  exact ⟨⟨fun i => Rep.coker (u i)⟩, t, fun j l => o.le (d j l) fun i => by linarith [(t i).dim (j • (x i).deg)]⟩

omit e in
theorem Fills.regular : Fills o g x M B → (M.RegularFrom o g x ↔ B.RegularFrom o g x) := fun ⟨_, t, c⟩ =>
  ⟨fun r j l => o.le (o.add (c.regular j l) (r j l)) fun i => ((t i).defect ..).2.1, fun r j l => o.le (o.add (r j l) (c.regular j l)) fun i => ((t i).defect ..).1⟩

end Family

variable (X R) in
structure Case where
  stage : ℕ
  (A B C : X.Rep R)
  [spaced₁ : Spaced A] [spaced₂ : Spaced B] [spaced₃ : Spaced C]
  seq : Seq A B C
  ι : Jets.Idx

attribute [instance] Case.spaced₁ Case.spaced₂ Case.spaced₃

structure Gauge (μ : ℕ → X.Rep R → ℝ) : Prop where
  bounded (o : Order (Case R X)) : SmallFrom o 0 (axesAt X γ Case.stage) ⟨Case.B⟩ → o fun c => |μ c.stage c.B|
  additive (o b : Order (Case R X)) : Absorbs γ o b Case.stage → RegularFrom o 0 (axesAt X γ Case.stage) ⟨Case.A⟩ → RegularFrom o 0 (axesAt X γ Case.stage) ⟨Case.C⟩ →
    SmallFrom b 0 (axesAt X γ Case.stage) ⟨Case.B⟩ → (o fun c => |μ c.stage c.B - (μ c.stage c.A + μ c.stage c.C)|) ∧
      o.times (card ·.ι) fun c => |μ c.stage (.pi fun _ : c.ι => c.B) - card c.ι * μ c.stage c.B|

namespace Gauge
variable {γ} {μ ν : ℕ → X.Rep R → ℝ} (h : Gauge γ μ) {A B C M : Family X R J}

def _root_.GaussianVarieties.Class.Order.along {T : Type*} (o : Order J) (p : J → T) : Order T := ⟨fun h => o (h ∘ p), o.zero, o.add, o.mul, fun a l => o.le a fun _ => l _⟩

include h

theorem small (a : M.SmallFrom o g (axesAt X γ f)) : o fun x => |μ (f x) (M.twist (axesAt X γ f) g x)| :=
  h.bounded (Order.along o fun x => ⟨f x, _, M.twist (axesAt X γ f) g x, _, seq_ker (𝟙 _) surjective_id, .of Unit⟩) fun j l =>
    o.le (a (j + g) (by omega)) fun _ => (dim_twist ..).trans_le (by rw [add_smul])

private theorem both (k : Absorbs γ o b f) (t : ∀ x, Seq (A x) (B x) (C x)) (a : A.RegularFrom o g (axesAt X γ f)) (c : C.RegularFrom o g (axesAt X γ f))
    (s : B.SmallFrom b g (axesAt X γ f)) (ι : J → Jets.Idx) : let z := axesAt X γ f
    (o fun x => |μ (f x) (B.twist z g x) - (μ (f x) (A.twist z g x) + μ (f x) (C.twist z g x))|) ∧
      o.times (card <| ι ·) fun x => |μ (f x) ((B.twist z g).pow ι x) - card (ι x) * μ (f x) (B.twist z g x)| :=
  let p (x) : Case R X := ⟨f x, _, B.twist (axesAt X γ f) g x, _, (t x).twist, ι x⟩
  (h.additive (Order.along o p) (Order.along b p) (fun _ _ p q r => k p q r) (fun j l => o.le (a (j + g) (by omega)) fun _ => (defect_twist ..).trans_le (by rw [add_smul]))
    (fun j l => o.le (c (j + g) (by omega)) fun _ => (defect_twist ..).trans_le (by rw [add_smul]))
    fun j l => b.le (s (j + g) (by omega)) fun _ => (dim_twist ..).trans_le (by rw [add_smul])).imp_right fun ⟨_, a, l⟩ => ⟨_, a, fun x => l (p x)⟩

theorem add (k : Absorbs γ o b f) (t : ∀ x, Seq (A x) (B x) (C x)) (a : A.RegularFrom o g (axesAt X γ f)) (c : C.RegularFrom o g (axesAt X γ f))
    (s : B.SmallFrom b g (axesAt X γ f)) :
    o fun x => |μ (f x) (B.twist (axesAt X γ f) g x) - (μ (f x) (A.twist (axesAt X γ f) g x) + μ (f x) (C.twist (axesAt X γ f) g x))| :=
  (h.both k t a c s fun _ => .of Unit).1

theorem pow (k : Absorbs γ o b f) (r : M.RegularFrom o g (axesAt X γ f)) (s : M.SmallFrom b g (axesAt X γ f)) (ι : J → Jets.Idx) :
    o.times (card <| ι ·) fun x => |μ (f x) ((M.pow ι).twist (axesAt X γ f) g x) - card (ι x) * μ (f x) (M.twist (axesAt X γ f) g x)| :=
  (h.both (A := ⟨fun x => Rep.ker (𝟙 (M x))⟩) k (fun _ => seq_ker (𝟙 _) surjective_id)
    (fun _ _ => o.le o.zero fun x => (defect_of_subsingleton (Rep.ker (𝟙 (M x))) _ ⟨fun m n => Subtype.ext (m.2.trans n.2.symm)⟩ _).le) r s ι).2

theorem sub (k : Absorbs γ o b f) (i : Fills o g (axesAt X γ f) A B) (r : B.RegularFrom o g (axesAt X γ f)) (s : B.SmallFrom b g (axesAt X γ f)) :
    o fun x => |μ (f x) (B.twist (axesAt X γ f) g x) - μ (f x) (A.twist (axesAt X γ f) g x)| :=
  have ⟨_, t, c⟩ := i
  o.le (o.add (h.add k t (i.regular.2 r) c.regular s) (h.small c)) fun _ => le_of_eq_of_le (congrArg _ (by ring)) (abs_add_le ..)

theorem diff (k : Gauge γ ν) : Gauge γ fun i M => μ i M - ν i M :=
  ⟨fun o a => o.le (o.add (h.1 o a) (k.1 o a)) fun _ => abs_sub .., fun o b p a c s =>
    ⟨o.le (o.add (h.2 o b p a c s).1 (k.2 o b p a c s).1) fun _ => le_of_eq_of_le (congrArg _ (by ring)) (abs_sub ..),
      Order.le _ (Order.add _ (h.2 o b p a c s).2 (k.2 o b p a c s).2) fun _ => le_of_eq_of_le (congrArg _ (by ring)) (abs_sub ..)⟩⟩

theorem twist (l : 0 ≤ g) : Gauge γ fun i M => μ i (M.twist (g • (axesAt X γ id i).deg)) :=
  ⟨fun _ a => h.small (M := ⟨Case.B⟩) fun j k => a j (by omega), fun o _ p a c s =>
    ⟨h.add (A := ⟨Case.A⟩) (B := ⟨Case.B⟩) (C := ⟨Case.C⟩) p Case.seq (fun j k => a j (by omega)) (fun j k => c j (by omega)) fun j k => s j (by omega),
      h.pow (M := ⟨Case.B⟩) p (fun j k => o.le (o.add (c j (by omega)) (a j (by omega))) fun x => (x.seq.defect ..).2.1) (fun j k => s j (by omega)) Case.ι⟩⟩

omit h in
theorem eventually {μ : ℤ → ℕ → X.Rep R → ℝ} (bounded : ∀ o : Order (Case R X), Small o (axesAt X γ Case.stage) ⟨Case.B⟩ → ∀ᶠ g in atTop, o fun c => |μ g c.stage c.B|)
    (additive : ∀ o b : Order (Case R X), Absorbs γ o b Case.stage → Regular o (axesAt X γ Case.stage) ⟨Case.A⟩ → Regular o (axesAt X γ Case.stage) ⟨Case.C⟩ →
      Small b (axesAt X γ Case.stage) ⟨Case.B⟩ → ∀ᶠ g in atTop, (o fun c => |μ g c.stage c.B - (μ g c.stage c.A + μ g c.stage c.C)|) ∧
        o.times (card ·.ι) fun c => |μ g c.stage (.pi fun _ : c.ι => c.B) - card c.ι * μ g c.stage c.B|) : ∀ᶠ g in atTop, Gauge γ (μ g) := by
  let z := axesAt X γ (Case.stage (R := R) (X := X))
  let T := {p : Order (Case R X) × Order (Case R X) // Absorbs γ p.1 p.2 Case.stage ∧ RegularFrom p.1 0 z ⟨Case.A⟩ ∧ RegularFrom p.1 0 z ⟨Case.C⟩ ∧ SmallFrom p.2 0 z ⟨Case.B⟩}
  filter_upwards [bounded (.inter fun o : {o // SmallFrom o 0 z ⟨Case.B⟩} => o.1) (eventually_atTop.2 ⟨0, fun j l o => o.2 j l⟩),
    additive (.inter fun t : T => t.1.1) (.inter fun t : T => t.1.2) (fun _ _ a b c t => t.2.1 a b (c t)) (eventually_atTop.2 ⟨0, fun j l t => t.2.2.1 j l⟩)
      (eventually_atTop.2 ⟨0, fun j l t => t.2.2.2.1 j l⟩) (eventually_atTop.2 ⟨0, fun j l t => t.2.2.2.2 j l⟩)] with g p ⟨q, _, r, l⟩
  exact ⟨fun o h => p ⟨o, h⟩, fun o b k a c s => ⟨q ⟨(o, b), k, a, c, s⟩, _, r ⟨(o, b), k, a, c, s⟩, l⟩⟩

end Gauge

variable [IsHard (lin R)] [AlgClosed R]

variable (X) in
theorem exists_round : ∃ ρ : ℕ → X.Rep R → ClassSpace X R, (∀ i (M : X.Rep R) [Spaced M], (∀ j ≥ (0 : ℤ), M.Good (j • (axesAt X γ id i).deg)) → ρ i M = M.cl) ∧
    ∀ (ℓ : ℕ → ClassSpace X R →ₗ[ℝ] ℝ), ∀ C ≥ 0, (∀ i x, |ℓ i x| ≤ C * e.norm R (S.units (γ.n i)) x) → Gauge γ fun i M => ℓ i (ρ i M) := by
  obtain ⟨N, K, K', w, ⟨C, C0, mem⟩, N0, eq⟩ := exists_kernels R X (γ.stages S)
  let ρ (g : ℤ) (i) (M : X.Rep R) := ClassSpace.twist (-g • (axesAt X γ id i).deg)
    (w i * (N i)⁻¹ • (K.round i (M.twist (g • (axesAt X γ id i).deg)) - K'.round i (M.twist (g • (axesAt X γ id i).deg))))
  let p := Case.stage (R := R) (X := X)
  let z := axesAt X γ p
  let o₁ := Order.inter fun o : {o // SmallFrom o 0 z ⟨Case.B⟩} => o.1
  let o := Order.inter fun o : {o // RegularFrom o 0 z ⟨Case.A⟩ ∧ RegularFrom o 0 z ⟨Case.C⟩} => o.1
  have a : Regular o z ⟨Case.A⟩ := eventually_atTop.2 ⟨0, fun j l o => o.2.1 j l⟩
  have c : Regular o z ⟨Case.C⟩ := eventually_atTop.2 ⟨0, fun j l o => o.2.2 j l⟩
  let H := {c : Case R X // ∀ j ≥ (0 : ℤ), c.B.Good (j • (z c).deg)}
  have k (K : Kernel X (γ.stages S) N) := ((K.comap fun c : H => c.1.stage).eventually_rounds_eq_app_twist (M := ⟨(·.1.B)⟩) (eventually_atTop.2 ⟨0, fun j l c => c.2 j l⟩)).and <|
    ((K.comap p).round_small (o := o₁) (M := ⟨Case.B⟩) (eventually_atTop.2 ⟨0, fun j l o => o.2 j l⟩)).and <|
    ((K.comap p).round_add (B := ⟨Case.B⟩) Case.seq a c).and ((K.comap p).round_pow (M := ⟨Case.B⟩) Case.ι (.middle Case.seq a c))
  obtain ⟨g, h, h'⟩ := ((k K).and (k K')).exists
  refine ⟨ρ g, fun i M _ good => ?_, fun ℓ D D0 l => ?_⟩
  · let c : H := ⟨⟨i, _, M, _, seq_ker (𝟙 _) surjective_id, .of Unit⟩, good⟩
    refine congr(ClassSpace.twist _ (w i * (N i)⁻¹ • ($(h.1 c) - $(h'.1 c)))).trans ((congrArg _ (eq ..)).trans ?_)
    rw [ClassSpace.twist_twist, neg_smul]; exact (congrArg (ClassSpace.twist · _) (neg_add_cancel _)).trans (ClassSpace.twist_zero _)
  have key {o : Order (Case R X)} {y y' : Case R X → ClassSpace X R} (a : o.times (N ∘ p) fun c => e.norm R (S.units (γ.n (p c))) (y c))
      (b : o.times (N ∘ p) fun c => e.norm R (S.units (γ.n (p c))) (y' c)) := o.le (o.mul D0
    (small_twist (small_diff (s := (γ.stages S).comap p) (w := w ∘ p) ⟨C, C0, fun _ => mem _⟩ (fun _ => N0 _) a b) (-g))) fun c => l (p c) _
  refine ⟨fun o s => o.le (key h.2.1 h'.2.1 ⟨o, s⟩) fun c => by simp only [sub_zero]; rfl, fun o _ _ a c _ =>
    ⟨o.le (key h.2.2.1 h'.2.2.1 ⟨o, a, c⟩) fun c => ?_, have ⟨_, r, l⟩ := key h.2.2.2 h'.2.2.2; ⟨_, r ⟨o, a, c⟩, fun c => le_trans ?_ (l c)⟩⟩⟩
  · simp only [ρ, ← map_add, ← map_sub, ← mul_add, ← mul_sub, ← smul_add, ← smul_sub]
    have k (a b c a' b' c' : ClassSpace X R) : b - b' - (a - a' + (c - c')) = b - (a + c) - (b' - (a' + c')) := by abel
    rw [k]; rfl
  · simp only [ρ, ← smul_eq_mul (Fintype.card _ : ℝ), ← map_smul, ← map_sub]
    have k (w a b a' b' : ClassSpace X R) (m n : ℝ) : w * n • (a - a') - m • (w * n • (b - b')) = w * n • (a - m • b - (a' - m • b')) := by simp only [Algebra.smul_def]; ring
    rw [k]; rfl

end GaussianVarieties.Class
