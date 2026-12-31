import Gln.GaussianModel.Ramanujan.Laminations.Operators.LinearEquations
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Limit
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Poles
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FrobeniusPowerBases
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong

namespace RamanujanBound.LeafTransversalData

open Filter Variety Covering TensorProduct

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {U : Type} [AddCommGroup U] [Module k U] {δ g : X.G} (p : ℕ) [hp : Fact p.Prime]
  [CharP k p] [PerfectField k] {Γ : Type} [Group Γ] {C : X.Covering Γ} (sm : X.SmoothAlong C.I) {x : X.Point} {γ : Γ} {J J' : Ideal X.A}

include sm in
theorem exists_witness (z : x ∈ C.Z) (J : Ideal X.A) : ∃ t : X.Form, t.val ∉ x.ideal ∧ ∀ e a, ∀ u : X.Form, u.val ∉ x.ideal →
    u.val * a ∈ J.map (X.frobenius p e).ring → t.val ^ p ^ e * a ∈ J.map (X.frobenius p e).ring := by
  obtain ⟨d, B, hs⟩ := x.exists_coneBasis p (sm.regular x z)
  obtain ⟨t, ht, max⟩ := exists_maximalFor_of_wellFoundedGT (fun t : X.Form => t.val ∉ x.ideal)
    (fun t => Submodule.comap (LinearMap.mulLeft X.A t.val) J) ⟨1, x.ideal.one_notMem⟩
  refine ⟨t * B.s, x.isPrime.mul_notMem ht hs, fun e a u hu h => ?_⟩
  have θ α {a} (h : a ∈ J.map (X.frobenius p e).ring) (b) : (B.dual e).θ α (a * b) ∈ J := by
    induction h using Submodule.span_induction generalizing b with
    | mem _ h => obtain ⟨a, h, rfl⟩ := h; rw [frobenius_ring, FrobDual.θ_mul]; exact J.mul_mem_right _ h
    | zero => simp
    | add _ _ _ _ h k => rw [add_mul, map_add]; exact add_mem (h _) (k _)
    | smul r a _ h => rw [smul_eq_mul, mul_comm r, mul_assoc]; exact h _
  rw [Form.val_mul, mul_pow, mul_assoc, ← (B.dual e).sum_θ, Finset.mul_sum]
  refine sum_mem fun α _ => ?_
  rw [← mul_assoc, ← mul_pow]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (X.frobenius p e).ring (@max (t * u) (x.isPrime.mul_notMem ht hu) (fun b h => ?_) _ ?_))
  · exact (mul_right_comm t.val b u.val ▸ J.mul_mem_right u.val h : t.val * u.val * b ∈ J)
  · have := θ α h (u.val ^ (p ^ e - 1))
    rw [mul_right_comm, mul_pow_sub_one (pow_ne_zero _ hp.out.ne_zero), FrobDual.θ_mul] at this
    exact (mul_assoc t.val u.val _ ▸ J.mul_mem_left t.val this : t.val * u.val * _ ∈ J)

include sm in
theorem exists_numerators {T : C.Piece} [X.Homog J] (base : X.zeros J ⊆ T.base) (g : X.G) : ∃ N : ℕ, ∀ s : X.Form, s.val ∈ X.irr ^ N →
    ∀ φ ∈ C.formal (X.const U) g, ∀ e, ∃ v ∈ X.constDeg U (p ^ e • s.deg + g),
      s.val ^ p ^ e • φ - C.toGerms v ∈ C.vanish _ T (J.map (X.frobenius p e).ring) := by
  obtain ⟨N, h⟩ := C.exists_clears_frobenius J p sm (base.trans T.base_subset) 0
  obtain ⟨e₀, h⟩ := eventually_atTop.1 (h g)
  choose n k using fun e => C.exists_clears (J.map (X.frobenius p e).ring) g
  refine ⟨N ⊔ (Finset.range e₀).sup n, fun s hs φ hφ e => ?_⟩
  obtain l | l := le_or_gt e₀ e
  · have := h e l s (Ideal.pow_le_pow_right le_sup_left hs)
    rw [smul_zero, zero_add] at this
    exact this T (by simpa) U φ hφ
  · exact k e (s ^ p ^ e) (Ideal.pow_mem_of_mem _ (Ideal.pow_le_pow_right (le_sup_of_le_right (Finset.le_sup (Finset.mem_range.2 l))) hs) _
      (pow_pos hp.out.pos _)) T (by simpa) U φ hφ

def Near (φ : C.Germs (Poly X U)) (x : X.Point) (γ : Γ) (J : Ideal X.A) (s : X.A) (F : ℕ → Poly X U) : Prop :=
  ∀ e m, s ^ p ^ e • φ x m γ - 1 ⊗ₜ F e ∈ (J.map (X.frobenius p e).ring • ⊤ : Submodule X.A _)

variable {p} [X.Integral] (W : Words U δ p) {φ : C.Germs (Poly X U)} {c s s' : X.Form} {F F' : ℕ → Poly X U}

omit [X.Projective] [PerfectField k] [X.Integral] in
theorem Near.mono (h : Near p φ x γ J s.val F) (t : X.Form) (ht : t.val ∉ x.ideal) (l : ∀ a ∈ J, t.val * a ∈ J') : Near p φ x γ J' s.val F := fun e m => by
  refine Submodule.smul_le.2 (fun a ha z _ => (Point.germ_cancel_mem (s := t ^ p ^ e) (mt (x.isPrime.mem_of_pow_mem _) ht)).1 ?_) (h e m)
  rw [← mul_smul]
  refine Submodule.smul_mem_smul (Ideal.map_le_iff_le_comap (K := Submodule.comap (LinearMap.mulLeft X.A _) (J'.map _)).2 (fun a h => ?_) ha) trivial
  simpa [mul_pow] using Ideal.mem_map_of_mem (X.frobenius p e).ring (l a h)

omit [X.Projective] [PerfectField k] [X.Integral] in
theorem Near.of_vanish {T : C.Piece} {φ} {v : ℕ → X.A ⊗[k] U} (m : (x, γ) ∈ T.pts)
    (h : ∀ e, s.val ^ p ^ e • φ - C.toGerms (v e) ∈ C.vanish _ T (J.map (X.frobenius p e).ring)) :
    Near p (C.mapGerms (letter X U) φ) x γ J s.val fun e => letter X U (v e) := fun e => by
  have := mapGerms_mem_vanish (letter X U) (h e)
  rw [map_sub, map_smul] at this
  exact mem_vanish.1 this x γ m

def Words.IsRoot (φ : C.Germs (Poly X U)) (c : X.Form) (ψ : C.Germs W.B) : Prop :=
  ∀ x γ J [X.Homog J] (s : X.Form) z F, W.IsFrac z s.deg c F → Near p φ x γ J s.val F → ∀ n, s.val • ψ x n γ - 1 ⊗ₜ z ∈ (J • ⊤ : Submodule X.A _)

variable {W} {z z' : W.B} {ψ ψ' : C.Germs W.B}

omit [X.Projective] [PerfectField k] in
theorem Words.IsRoot.eq (r : W.IsRoot φ c ψ) (f : W.IsFrac z s.deg c F) {m n} (h : Near p φ x γ (C.I ^ n) s.val F) (l : m ≤ n) :
    s.val • ψ x m γ = 1 ⊗ₜ z :=
  sub_eq_zero.1 (Submodule.smul_le (P := ⊥).2 (fun _ h z _ => (Submodule.mem_bot _).2 (Point.smul_germ (Ideal.pow_le_pow_right l h) z))
    (r x γ _ s z F f h m))

include sm

theorem Near.agree [X.Homog J] (hx : x ∈ C.Z) {n : ℕ} (l : C.I ^ n ≤ J) (h : Near p φ x γ J s.val F) (h' : Near p φ x γ J s'.val F')
    (f : W.IsFrac z s.deg c F) (f' : W.IsFrac z' s'.deg c F') :
    ∃ t : X.Form, t.val ∉ x.ideal ∧ t.val • (s.val • z' - s'.val • z) ∈ (J • ⊤ : Submodule X.A W.B) := by
  obtain ⟨t, ht, H⟩ := exists_witness p sm hx J
  refine ⟨t, ht, (((f'.smul s.mem rfl).sub (f.smul s'.mem (add_comm ..))).smul t.mem rfl).mem_smul (.of_forall fun e w => ?_)⟩
  obtain ⟨m, k⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (l.trans (X.le_radical_map_frobenius p e J)) (IsNoetherian.noetherian _)
  have := sub_mem (Submodule.smul_mem _ (s'.val ^ p ^ e) (h e (n * m))) (Submodule.smul_mem _ (s.val ^ p ^ e) (h' e (n * m)))
  rw [smul_sub, smul_sub, smul_comm (s'.val ^ p ^ e) (s.val ^ p ^ e), sub_sub_sub_cancel_left, ← tmul_smul, ← tmul_smul, ← tmul_sub,
    Point.one_tmul_mem, pow_mul, sup_of_le_right k] at this
  obtain ⟨u, hu, k⟩ := this
  exact H e _ u hu (Submodule.smul_induction_on (p := fun F : Poly X U => F.coeff w ∈ J.map (X.frobenius p e).ring) k
    (fun _ h _ _ => Ideal.mul_mem_right _ _ h) fun _ _ => add_mem)

variable (W) {φ : C.Germs (X.A ⊗[k] U)} (hφ : φ ∈ C.formal (X.const U) g) (hc : c.val ∉ X.torsion X.A) (hg : g + δ = c.deg)

omit sm [X.Projective] [PerfectField k] in
include hc hg in
theorem Words.exists_letters {a} {v : ℕ → X.A ⊗[k] U} (h : ∀ e, v e ∈ X.constDeg U (p ^ e • a + g)) : ∃ z, W.IsFrac z a c fun e => letter X U (v e) :=
  W.exists_div hc ⟨1, fun e => letter_mem (h e) (by rw [add_assoc, hg])⟩

variable [C.Small]

include hφ hc hg

theorem Words.exists_near (y : X.Point) (n : ℕ) (γ : Γ) : ∃ (s : X.Form) (z F : _), s.val ∉ y.ideal ∧ W.IsFrac z s.deg c F ∧
    ∀ x ∈ C.Z, x ≤ y → ∀ ε, ε * C.move x y = γ → Near p (C.mapGerms (letter X U) φ) x ε (C.I ^ n) s.val F := by
  obtain ⟨T, a⟩ := Small.out (C := C) y γ
  obtain ⟨J, _, base, -, t, ht, l⟩ := a.exists_ideal n
  obtain ⟨N, H⟩ := LeafTransversalData.exists_numerators (U := U) p sm base g
  obtain ⟨s, m, hs⟩ := exists_form y.relevant
  choose v mem h using H (s ^ N) (Ideal.pow_mem_pow m N) φ hφ
  obtain ⟨z, f⟩ := W.exists_letters hc hg mem
  exact ⟨_, z, _, mt (y.isPrime.mem_of_pow_mem _) hs, f, fun x hx k ε e => (Near.of_vanish (a x hx k ε e) h).mono t (fun m => ht (k m)) l⟩

theorem Words.exists_isRoot : ∃ ψ, W.IsRoot (C.mapGerms (letter X U) φ) c ψ := by
  choose s z F hs f h using W.exists_near sm hφ hc hg
  have (x : X.Point) (n γ) : ∃ ψ : x.Germ (C.I ^ n) ⊗[X.A] W.B, (s x n γ).val • ψ = 1 ⊗ₜ z x n γ :=
    let ⟨u, e⟩ := (Point.isUnit_germ (J := C.I ^ n) (hs x n γ)).exists_right_inv
    ⟨u ⊗ₜ _, by rw [smul_tmul', Algebra.smul_def, e]⟩
  choose ψ e using this
  refine ⟨ψ, fun x γ J _ s' z' F' f' h' n => ?_⟩
  by_cases hx : x ∈ C.Z
  swap; · exact germ_subsingleton hx 0 (s'.val • ψ x n γ - _) ▸ zero_mem _
  rw [← Point.germ_cancel_mem (hs x n γ), smul_sub, smul_comm, e, ← tmul_smul, ← tmul_smul, ← tmul_sub, Point.one_tmul_mem]
  exact Near.agree sm hx le_sup_left (h'.mono 1 x.ideal.one_notMem fun _ h => by simpa using Ideal.mem_sup_right h)
    ((h x n γ x hx le_rfl γ (by rw [C.move_self hx, mul_one])).mono 1 x.ideal.one_notMem fun _ h => by simpa using Ideal.mem_sup_left h) f' (f ..)

variable {W} (r : W.IsRoot (C.mapGerms (letter X U) φ) c ψ)

include r

theorem Words.IsRoot.mem : ψ ∈ C.formal W.mod 0 := fun y n γ =>
  let ⟨s, z, _, hs, f, h⟩ := W.exists_near sm hφ hc hg y n γ
  ⟨s, hs, z, (zero_add s.deg).symm ▸ f.mem, fun x hx l _ k ε e => r.eq f (h x hx l ε e) k⟩

theorem Words.IsRoot.unique (r' : W.IsRoot (C.mapGerms (letter X U) φ) c ψ') : ψ = ψ' := germs_ext fun x hx n γ => by
  obtain ⟨s, z, _, hs, f, h⟩ := W.exists_near sm hφ hc hg x n γ
  have := h x hx le_rfl γ (by rw [C.move_self hx, mul_one])
  rw [← Point.germ_cancel hs, r.eq f this le_rfl, r'.eq f this le_rfl]

end RamanujanBound.LeafTransversalData
