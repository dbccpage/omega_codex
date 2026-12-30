import Gln.GaussianModel.SteinbergForms.Leaf.Morse.CohomologyGrowth
namespace SteinbergForms.Leaf.Morse
open RamanujanBound RamanujanBound.Variety Filter MvPolynomial

variable {k κ P : Type} [CommRing k] [Field κ] {X : Variety k}

variable (X κ P) in
structure Reduction where
  set : Set P
  red : X.A →+* P → κ

namespace Reduction
variable (R : Reduction κ P X) {𝒰 𝒱 : Ultrafilter P} {x y : X.Point} {a b : X.G} {f g : P → κ}

structure Over (𝒰 : Ultrafilter P) (x : X.Point) : Prop where
  mem : ∀ᶠ z in 𝒰, z ∈ R.set
  iff (s : X.Form) : s.val ∈ x.ideal ↔ ∀ᶠ z in 𝒰, R.red s.val z = 0

def Reg (𝒰 : Ultrafilter P) (a : X.G) (f : P → κ) : Prop :=
  ∃ s t : X.Form, s.deg = t.deg + a ∧ (∀ᶠ z in 𝒰, R.red t.val z ≠ 0) ∧ ∀ z ∈ R.set, R.red s.val z = R.red t.val z * f z

structure System (a : X.G) (L : Set (P → κ)) : Prop where
  reg {𝒰 : Ultrafilter P} : R.set ∈ 𝒰 → ∀ f ∈ L, R.Reg 𝒰 a f
  gen {𝒰 : Ultrafilter P} {x} : R.Over 𝒰 x → ∃ f ∈ L, ∀ᶠ z in 𝒰, f z ≠ 0

def points : Set X.Point := {x | ∃ 𝒰, R.Over 𝒰 x}

class Proper : Prop where
  upper : IsUpperSet R.points
  finite : ∀ x ∈ R.points, Finite (k ⧸ x.ideal.comap (algebraMap k X.A))

variable {R}

theorem Over.notMem (h : R.Over 𝒰 x) {s : X.Form} : s.val ∉ x.ideal ↔ ∀ᶠ z in 𝒰, R.red s.val z ≠ 0 := by rw [h.iff, Ultrafilter.eventually_not]

namespace Reg
theorem form (s : X.Form) : R.Reg 𝒰 s.deg (R.red s.val) := ⟨s, 1, by simp⟩

theorem add (h : R.Reg 𝒰 a f) (k : R.Reg 𝒰 a g) : R.Reg 𝒰 a (f + g) := by
  obtain ⟨s, t, d, n, e⟩ := h; obtain ⟨u, v, d', n', e'⟩ := k
  refine ⟨⟨(t * v).deg + a, s.val * v.val + t.val * u.val, add_mem (X.mul_mem s.mem v.mem ?_) (X.mul_mem t.mem u.mem ?_)⟩, t * v, rfl,
    by simpa using n.and n', fun z m => by simp [e z m, e' z m]; ring⟩ <;> simp only [d, d', Form.deg_mul] <;> abel

theorem mul (h : R.Reg 𝒰 a f) (k : R.Reg 𝒰 b g) : R.Reg 𝒰 (a + b) (f * g) := by
  obtain ⟨s, t, d, n, e⟩ := h; obtain ⟨u, v, d', n', e'⟩ := k
  exact ⟨s * u, t * v, by simp only [d, d', Form.deg_mul]; abel, by simpa using n.and n', fun z m => by simp [e z m, e' z m]; ring⟩

theorem inv (h : R.Reg 𝒰 a f) (m : R.set ∈ 𝒰) (o : ∀ᶠ z in 𝒰, f z ≠ 0) : R.Reg 𝒰 (-a) f⁻¹ := by
  obtain ⟨s, t, d, n, e⟩ := h
  refine ⟨s * t, s * s, by simp only [d, Form.deg_mul]; abel, by filter_upwards [n, o, m] with z n o m; simp [e z m, n, o], fun z m => ?_⟩
  by_cases o : f z = 0 <;> simp [e z m, o]; field_simp

theorem div (h : R.Reg 𝒰 a f) (k : R.Reg 𝒰 a g) (m : R.set ∈ 𝒰) (o : ∀ᶠ z in 𝒰, g z ≠ 0) : R.Reg 𝒰 0 (f / g) := by
  simpa [div_eq_mul_inv] using h.mul (k.inv m o)

theorem zero_of_le (h : R.Reg 𝒱 a f) (u : R.Over 𝒰 x) (v : R.Over 𝒱 y) (l : x ≤ y) (o : ∀ᶠ z in 𝒰, f z = 0) : ∀ᶠ z in 𝒱, f z = 0 := by
  obtain ⟨s, t, -, n, e⟩ := h
  filter_upwards [n, v.mem, (v.iff s).1 (l ((u.iff s).2 (by filter_upwards [o, u.mem] with z o m; simp [e z m, o])))] with z n m o
  simpa [e z m, n] using o
end Reg

theorem cut [X.Projective] [R.Proper] (u : R.Over 𝒰 x) (h : ∀ 𝒱 : Ultrafilter P, R.set ∈ 𝒱 → R.Reg 𝒱 a f) (o : ∀ᶠ z in 𝒰, f z ≠ 0) {T : Set X.Point}
    (l : ∀ y ≥ x, ∀ 𝒱, R.Over 𝒱 y → (∀ᶠ z in 𝒱, f z = 0) → y ∈ T) : Cut x a T := by
  obtain ⟨s, t, d, n, e⟩ := h 𝒰 u.mem
  refine .of_forms (u.notMem.2 (by filter_upwards [n, o, u.mem] with z n o m; simp [e z m, n, o])) (u.notMem.2 n) d fun y le => ?_
  obtain ⟨𝒱, v⟩ := Proper.upper le ⟨𝒰, u⟩
  obtain ⟨s', t', d', n', e'⟩ := h 𝒱 v.mem
  refine ⟨s'.val, t'.val, v.notMem.2 n', (u.iff ⟨_, _, sub_mem (t' * s).mem (X.mul_mem s'.mem t.mem ?_)⟩).2 (u.mem.mono fun z m => ?_), fun m => l y le 𝒱 v ?_⟩
  · simp only [d, d', Form.deg_mul]; abel
  · simp [e z m, e' z m]; ring
  · filter_upwards [(v.iff s').1 m, n', v.mem] with z o n m; simpa [e' z m, n] using o
end Reduction

variable (p : ℕ) [Algebra (ZMod p) κ] {𝒰 𝒱 : Ultrafilter P} {r : ℕ}

def Indep (𝒰 : Ultrafilter P) (t : Fin r → P → κ) : Prop := ∀ F : MvPolynomial (Fin r) (ZMod p), (∀ᶠ z in 𝒰, aeval t F z = 0) → F = 0

def Ratio (F : Set (Set (P → κ))) (𝒰 : Ultrafilter P) (t : P → κ) : Prop := ∃ L ∈ F, ∃ g ∈ L, ∃ h ∈ L, (∀ᶠ z in 𝒰, h z ≠ 0) ∧ t = g / h

def HasImageDimensionLt (F : Set (Set (P → κ))) (r : ℕ) (𝒰 : Ultrafilter P) : Prop := ∀ t : Fin r → P → κ, (∀ i, Ratio F 𝒰 (t i)) → ¬Indep p 𝒰 t

namespace Reduction
variable (R : Reduction κ P X) {x y : X.Point} {a : X.G} {f : P → κ} {F : Set (Set (P → κ))} {L : Set (P → κ)} {t : Fin r → P → κ}

def locus (F : Set (Set (P → κ))) (r : ℕ) : Set X.Point := {x | ∃ 𝒰, R.Over 𝒰 x ∧ HasImageDimensionLt p F r 𝒰}

variable {R p}

theorem Reg.aeval (h : ∀ i, R.Reg 𝒰 0 (t i)) (F : MvPolynomial (Fin r) (ZMod p)) : R.Reg 𝒰 0 (aeval t F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
    simpa only [map_intCast] using Reg.form (R := R) ⟨0, c, SetLike.intCast_mem_graded _ c⟩
  | add _ _ a b => simpa only [map_add] using a.add b
  | mul_X _ i a => simpa using a.mul (h i)

section
variable (u : R.Over 𝒰 x) (v : R.Over 𝒱 y) (l : x ≤ y)
include u v l

theorem indep_cons (h : ∀ i, R.Reg 𝒱 0 (t i)) (k : R.Reg 𝒱 0 f) (n : ∀ᶠ z in 𝒰, f z ≠ 0) (o : ∀ᶠ z in 𝒱, f z = 0) (I : Indep p 𝒱 t) :
    Indep p 𝒰 (Fin.cons f t) := by
  let E := Polynomial.eval₂RingHom (aeval (R := ZMod p) t).toRingHom f
  have e : E.comp (finSuccEquiv (ZMod p) r).toRingHom = (aeval (Fin.cons f t)).toRingHom := ringHom_ext (by simp [E, finSuccEquiv_apply])
    (Fin.cases (by simp [E, finSuccEquiv_X_zero]) (by simp [E, finSuccEquiv_X_succ]))
  have div (Q z) : E Q z = E Q.divX z * f z + aeval t (Q.coeff 0) z := by
    conv_lhs => rw [← Q.divX_mul_X_add]
    simp [E]
  have zero (Q) (q : ∀ᶠ z in 𝒰, E Q z = 0) : Q.coeff 0 = 0 := by
    have : R.Reg 𝒱 0 (E Q) := by
      obtain ⟨F, rfl⟩ := (finSuccEquiv (ZMod p) r).surjective Q
      exact (RingHom.congr_fun e F).symm.subst (motive := R.Reg 𝒱 0) (.aeval (Fin.cases k h) F)
    exact I _ (by filter_upwards [this.zero_of_le u v l q, o] with z q o; rw [div, o] at q; simpa using q)
  have all (j Q) (q : ∀ᶠ z in 𝒰, E Q z = 0) : Q.coeff j = 0 := by
    induction j generalizing Q with
    | zero => exact zero Q q
    | succ j ih => exact Polynomial.coeff_divX.symm.trans (ih _ (by filter_upwards [q, n] with z o n; rw [div, zero Q q] at o; simpa [n] using o))
  exact fun F q => (map_eq_zero_iff _ (finSuccEquiv (ZMod p) r).injective).1 (Polynomial.ext fun j => all j _ (q.mono fun z => congr($e F z).trans))

theorem ratio_of_le (h : ∀ L ∈ F, ∃ a, R.System a L) (k : Ratio F 𝒱 f) : R.Reg 𝒱 0 f ∧ Ratio F 𝒰 f := by
  obtain ⟨L, m, f, hf, g, hg, n, rfl⟩ := k
  obtain ⟨a, s⟩ := h L m
  exact ⟨(s.reg v.mem f hf).div (s.reg v.mem g hg) v.mem n, L, m, f, hf, g, hg,
    Ultrafilter.eventually_not.2 (mt ((s.reg v.mem g hg).zero_of_le u v l) (Ultrafilter.eventually_not.1 n)), rfl⟩
end

theorem bound_zero [Fact p.Prime] {i A e} : Bound i A e (R.locus p F 0) := fun _ ⟨_, _, h⟩ => (h ![] (·.elim0) fun F o => by
  obtain ⟨c, rfl⟩ := C_surjective _ F
  simpa using o.exists.choose_spec).elim

variable [X.Projective] [R.Proper]

theorem System.cut_succ (s : R.System a L) (h : ∀ L ∈ F, ∃ a, R.System a L) (m : L ∈ F) (i : x ∈ R.locus p F (r + 1)) : Cut x a (R.locus p F r) := by
  obtain ⟨𝒰, u, few⟩ := i
  obtain ⟨f, hf, n⟩ := s.gen u
  refine cut u (fun _ m => s.reg m f hf) n fun y l 𝒱 v o => ⟨𝒱, v, fun t k I => ?_⟩
  obtain ⟨g, hg, n'⟩ := s.gen v
  have K (i) := ratio_of_le u v l h (k i)
  have G := ratio_of_le u v l h ⟨L, m, f, hf, g, hg, n', rfl⟩
  have N := Ultrafilter.eventually_not.2 (mt ((s.reg v.mem g hg).zero_of_le u v l) (Ultrafilter.eventually_not.1 n'))
  exact few _ (Fin.cases G.2 fun i => (K i).2) (indep_cons u v l (fun i => (K i).1) G.1 (by simpa using n.and N) (o.mono (by simp +contextual)) I)

theorem System.cut_same (s : R.System a L) (h : ∀ L ∈ F, ∃ a, R.System a L) (i : x ∈ R.locus p F r) : Cut x a (R.locus p F r) := by
  obtain ⟨𝒰, u, few⟩ := i
  obtain ⟨f, hf, n⟩ := s.gen u
  refine cut u (fun _ m => s.reg m f hf) n fun y l 𝒱 v _ => ⟨𝒱, v, fun t k I => ?_⟩
  have K (i) := ratio_of_le u v l h (k i)
  exact few t (fun i => (K i).2) fun F o => I F ((Reg.aeval (fun i => (K i).1) F).zero_of_le u v l o)

theorem bound_succ {i e} {A : Set X.G} (fin : A.Finite) (h : ∀ x ∈ R.locus p F r, ∀ a ∈ A, Step A e (size i (sheaf x)) a) :
    Bound i A (e + 1) (R.locus p F r) := fun x m => .of_step (size_ne_top (Proper.finite x (m.imp fun _ => And.left))) fin (h x m)

variable [Fact p.Prime] (sys : ∀ L ∈ F, ∃ a, R.System a L) {A : Set X.G}
include sys

section
variable (all : ∀ a, ∃ b c, a = b + -c ∧ ∃ L ∈ F, R.System b L ∧ ∃ M ∈ F, R.System c M) (fin : A.Finite)
include all fin

theorem step_any : ∀ i ≤ 1, ∀ x ∈ R.locus p F (r + 1), ∀ a, Step A r (size i (sheaf x)) a := by
  have step {r} (B : ∀ i ≤ 1, Bound i A r (R.locus p F r)) : ∀ i ≤ 1, ∀ x ∈ R.locus p F (r + 1), ∀ a, Step A r (size i (sheaf x)) a := by
    intro i l x m a
    obtain ⟨b, c, rfl, L, hL, s, M, hM, t⟩ := all a
    refine ((s.cut_succ sys hL m).step (B i l)).add ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [(t.cut_succ sys hM m).back₀, (t.cut_succ sys hM m).back₁ (B 0 zero_le_one)]
  induction r with
  | zero => exact step fun _ _ => bound_zero
  | succ r ih => exact step fun i l => bound_succ fin fun x m a _ => ih i l x m a

theorem bound_nef (nef : ∀ a ∈ A, ∃ L ∈ F, R.System a L) : Bound 1 A r (R.locus p F (r + 1)) := by
  induction r with
  | zero =>
    refine fun x m => Grows.one.mono (fun d => ?_) le_rfl
    obtain ⟨h, H⟩ := Projective.exists_polarises (X := X)
    obtain ⟨n, z⟩ := (H.ample.eventually_H_eq_bot (M := sheaf x) .of_finite 0).exists
    obtain ⟨q, Q, l⟩ := step_any sys all fin 1 le_rfl x m (d - (0 + n • h))
    obtain ⟨C, c⟩ := Q (n • h)
    simpa [rate] using (l _).trans (mul_le_mul' (size_bot (z 0)) (c 0 0 (.zero 0)))
  | succ r ih => exact bound_succ fin fun x m a h => let ⟨L, l, s⟩ := nef a h; (s.cut_succ sys l m).step ih
end

theorem bound_thin (fin : A.Finite) (h : ∀ a ∈ A, ∃ b c, a = b + -c ∧ ∃ L ∈ F, R.System b L ∧ ∃ M, R.System c M) :
    Bound 1 A (r + 1) (R.locus p F r) := by
  have zero (r) : Bound 0 A r (R.locus p F r) := by
    induction r with
    | zero => exact bound_zero
    | succ r ih =>
      refine bound_succ fin fun x m a i => ?_
      obtain ⟨b, c, rfl, L, l, s, M, t⟩ := h a i
      exact ((s.cut_succ sys l m).step ih).add (t.cut_same sys m).back₀
  induction r with
  | zero => exact bound_zero
  | succ r ih =>
    refine bound_succ fin fun x m a i => ?_
    obtain ⟨b, c, rfl, L, l, s, M, t⟩ := h a i
    exact ((s.cut_succ sys l m).step ih).add ((t.cut_same sys m).back₁ (zero _))

theorem mixed {B Z : Set X.G} (fin : A.Finite) (fin' : B.Finite) (nef : ∀ a ∈ A, ∃ L ∈ F, R.System a L) {b c} (hb : b ∈ A) (hc : R.System c L)
    (reg : ∀ 𝒰 : Ultrafilter P, R.set ∈ 𝒰 → R.Reg 𝒰 (b - c) f) (thin : ∀ 𝒰 : Ultrafilter P, R.set ∈ 𝒰 → (∀ᶠ z in 𝒰, f z = 0) → HasImageDimensionLt p F r 𝒰)
    (dim : ∀ 𝒰 : Ultrafilter P, R.set ∈ 𝒰 → ∀ t : Fin (r + 3) → _, (∀ i, R.Reg 𝒰 0 (t i)) → ¬Indep p 𝒰 t)
    (free : ∀ a ∈ Z, ∃ g : P → κ, (∀ z ∈ R.set, g z ≠ 0) ∧ ∀ 𝒰 : Ultrafilter P, R.set ∈ 𝒰 → R.Reg 𝒰 a g)
    {M : X.Mod} (coh : X.Coherent M) (supp : X.supp M ⊆ R.points) : Mixed (A ∪ {b - c}) B Z (r + 2) (size 1 M) := by
  refine size_induction coh ⟨0, by simp⟩ (fun f g q ⟨C, c⟩ ⟨D, d⟩ l => ⟨C + D, fun _ _ _ _ x y t i => ?_⟩) fun x m => ?_
  · rw [add_mul, pow_add]; exact (l _).trans (mul_le_mul' (c _ _ _ _ x y t i) (d _ _ _ _ x y t i))
  obtain ⟨𝒰, u⟩ := supp m
  let E := {L | ∃ a, R.System a L}
  have forms {a} (h : X.Generated a) : R.System a (R.red '' X.deg a) :=
    ⟨fun _ _ ⟨s, m, e⟩ => e ▸ .form ⟨a, s, m⟩, fun {_ x} u => let ⟨s, m, n⟩ := h x; ⟨_, ⟨s, m, rfl⟩, (u.notMem (s := ⟨a, s, m⟩)).1 n⟩⟩
  have all (a) : ∃ b c, a = b + -c ∧ ∃ L ∈ E, R.System b L ∧ ∃ M ∈ E, R.System c M := by
    obtain ⟨h, H⟩ := Projective.exists_polarises (X := X)
    obtain ⟨n, s, t⟩ := ((H.ample.eventually_generated a).and (H.ample.eventually_generated 0)).exists
    exact ⟨_, _, by abel, _, ⟨_, forms s⟩, forms s, _, ⟨_, forms t⟩, forms t⟩
  have m : x ∈ R.locus p E (r + 3) := ⟨𝒰, u, fun t h => dim 𝒰 u.mem t fun i => (ratio_of_le u u le_rfl (fun _ => id) (h i)).1⟩
  have fin₁ := fin.union (Set.finite_singleton (b - c))
  refine Grows.mixed ?_ fin' (step_any (fun _ => id) all (fin₁.union fin') 1 le_rfl x m) fun a i => let ⟨g, n, h⟩ := free a i
    Cut.le (cut u h (u.mem.mono n) fun _ _ _ v o => let ⟨z, m, o⟩ := (v.mem.and o).exists; n z m o)
  have T : Bound 1 (A ∪ {b - c}) (r + 1) (R.locus p F r) := bound_thin sys fin₁ <| by
    rintro a (h | rfl)
    · obtain ⟨L, l, s⟩ := nef a h; exact ⟨a, 0, by simp, L, l, s, _, forms fun _ => zero_mem _⟩
    · obtain ⟨L, l, s⟩ := nef b hb; exact ⟨b, c, by abel, L, l, s, _, hc⟩
  by_cases o : ∀ᶠ z in 𝒰, f z = 0
  · exact (T x ⟨𝒰, u, thin 𝒰 u.mem o⟩).mono le_rfl (by omega)
  refine (bound_nef (fun _ => id) all fin (fun a h => let ⟨L, _, s⟩ := nef a h; ⟨L, ⟨a, s⟩, s⟩) x m).union (Set.finite_singleton _) ?_
  rintro _ rfl
  exact (cut u reg (Ultrafilter.eventually_not.2 o) fun y _ 𝒱 v o => by exact ⟨𝒱, v, thin 𝒱 v.mem o⟩).step T

end SteinbergForms.Leaf.Morse.Reduction
