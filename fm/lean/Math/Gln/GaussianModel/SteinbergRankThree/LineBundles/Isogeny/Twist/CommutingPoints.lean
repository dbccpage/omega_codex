import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.SegreRankOne
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.IsogenyBaseChange
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.NoncommRing
noncomputable section
namespace SteinbergRankThree.Isogeny
open AddMonoidAlgebra
variable {A C E V G S : Type*} [CommRing A] [Ring C] [Ring E] [AddCommGroup V] [Module E V] [AddCommMonoid G] [SetLike S V] [AddSubgroupClass S V]
  {T : G → S} {d : G} {φ : C →+* E} {ι : A →+* E} {u : Coeffs C} {t : C} {Q : Pt A} {m n : ℕ} {p q : Poly C Unit × E}

variable (φ ι Q) in
def forms (n : ℕ) : AddSubgroup (Poly C Unit × E) :=
  .closure {p | ∃ c i k, i + k = n ∧ p = (single (.single () k) c, φ c * ι (Q.x₀ ^ i * Q.x₁ ^ k))}

namespace forms

theorem ext (h : p ∈ forms φ ι Q n) (k : q ∈ forms φ ι Q n) (e : p.1 = q.1) : p.2 = q.2 := by
  let F : ((Unit →₀ ℕ) →₀ C) →+ E := Finsupp.liftAddHom fun k => (AddMonoidHom.mulRight (ι (Q.x₀ ^ (n - k ()) * Q.x₁ ^ k ()))).comp φ
  have {p} (h : p ∈ forms φ ι Q n) : p.2 = F p.1.coeff := by
    induction h using AddSubgroup.closure_induction with
    | mem _ h => obtain ⟨c, i, k, rfl, rfl⟩ := h; simp [F]
    | zero => simp
    | add _ _ _ _ a b => simp [a, b]
    | neg _ _ a => simp [a]
  rw [this h, this k, e]

theorem const (c : C) : (single 0 c, φ c) ∈ forms φ ι Q 0 := AddSubgroup.subset_closure ⟨c, 0, 0, by simp⟩

variable (c : ∀ x y, Commute (φ x) (ι y))
include c

theorem mul (h : p ∈ forms φ ι Q m) (k : q ∈ forms φ ι Q n) : p * q ∈ forms φ ι Q (m + n) := by
  refine (AddSubgroup.closure_le ((forms φ ι Q (m + n)).comap (.mulRight q))).2 (fun p h =>
    (AddSubgroup.closure_le ((forms φ ι Q (m + n)).comap (.mulLeft p))).2 ?_ k) h
  obtain ⟨x, i, r, rfl, rfl⟩ := h
  rintro _ ⟨y, j, l, rfl, rfl⟩
  refine AddSubgroup.subset_closure ⟨x * y, i + j, r + l, by omega, Prod.ext (by simp) ?_⟩
  simp only [AddMonoidHom.coe_mulLeft, Prod.snd_mul, (c y _).symm.mul_mul_mul_comm, ← map_mul]; congr 2; ring

theorem pow (h : p ∈ forms φ ι Q m) : ∀ n, p ^ n ∈ forms φ ι Q (m * n)
  | 0 => AddSubgroup.subset_closure ⟨1, 0, 0, rfl, Prod.ext (by simp [one_def]) (by simp)⟩
  | n + 1 => pow_succ p n ▸ mul c (pow h n) h

variable (u Q) in
theorem point (f) : ((u.generic () f).x₀, ((u.map φ).point (Q.map ι) f).x₀) ∈ forms φ ι Q 1 ∧
    ((u.generic () f).x₁, ((u.map φ).point (Q.map ι) f).x₁) ∈ forms φ ι Q 1 ∧ ((u.generic () f).η, ((u.map φ).point (Q.map ι) f).η) ∈ forms φ ι Q 2 := by
  have a : (1, ι Q.x₀) ∈ forms φ ι Q 1 := AddSubgroup.subset_closure ⟨1, 1, 0, by simp [one_def]⟩
  have b : (single (.single () 1) 1, ι Q.x₁) ∈ forms φ ι Q 1 := AddSubgroup.subset_closure ⟨1, 0, 1, by simp⟩
  have l (x y) := add_mem (mul c (const x) a) (mul c (const y) b)
  have q (x y z) := add_mem (add_mem (mul c (const x) (pow c a 2)) (mul c (const y) (mul c a b))) (mul c (const z) (pow c b 2))
  cases f; exacts [⟨a, b, q _ _ _⟩, ⟨l _ _, l _ _, q _ _ _⟩]

end forms

theorem HasDeg.point (o : ∀ x, HasDeg T (φ x) 0) (a : HasDeg T (ι Q.x₀) d) (b : HasDeg T (ι Q.x₁) d) (u : Coeffs C) (f) :
    letI P := (u.map φ).point (Q.map ι) f; HasDeg T P.x₀ d ∧ HasDeg T P.x₁ d ∧ HasDeg T P.η (2 • d) := by
  have q (x y z) := (((o x).const_mul (a.pow 2)).add ((o y).const_mul (a.mul b).cast)).add ((o z).const_mul (b.pow 2))
  have l (x y) := ((o x).const_mul a).add ((o y).const_mul b)
  cases f; exacts [⟨a, b, q _ _ _⟩, ⟨l _ _, l _ _, q _ _ _⟩]

namespace Coeffs.IsIsogeny
variable (h : u.IsIsogeny t) (c : ∀ x y, Commute (φ x) (ι y))
include h c

variable (Q) in
theorem commute_point (f f') : ∀ a ∈ ((u.map φ).point (Q.map ι) f).coords, ∀ b ∈ ((u.map φ).point (Q.map ι) f').coords, Commute a b := by
  have key (f) : ∀ a ∈ ((u.map φ).point (Q.map ι) f).coords, ∃ p ∈ (u.generic () f).coords, ∃ n, (p, a) ∈ forms φ ι Q n :=
    have ⟨x, y, z⟩ := forms.point u Q c f
    Pt.forall_coords.2 ⟨⟨_, .inl rfl, _, x⟩, ⟨_, .inr (.inl rfl), _, y⟩, _, .inr (.inr rfl), _, z⟩
  intro a k b l
  obtain ⟨p, k, m, x⟩ := key f a k
  obtain ⟨q, l, n, y⟩ := key f' b l
  exact forms.ext (q := (q, b) * (p, a)) (forms.mul c x y) (add_comm n m ▸ forms.mul c y x) (h.commute _ _ _ k _ l)

variable (Q) in
theorem lies (f) : ((u.map φ).point (Q.map ι) f).Lies (φ (bif f then 0 else t)) := by
  have ⟨x, y, z⟩ := forms.point u Q c f
  have l : (u.generic () f).Lies (single 0 (bif f then 0 else t)) := by cases f; exacts [h.source, by simpa using h.target]
  generalize (bif f then 0 else t) = r at l
  simp only [Pt.Lies, two_mul] at l ⊢
  exact forms.ext (forms.pow c z 2) (add_mem (sub_mem (forms.pow c x 4)
    (forms.mul c (forms.mul c (add_mem (forms.const r) (forms.const r)) (forms.pow c x 2)) (forms.pow c y 2))) (forms.pow c y 4)) l

open TrivSqZeroExt in
theorem deriv {r} (e : φ t = ι r) (α β : A) : letI Θ := ((u.map φ).point (Q.map ι) false).η
    letI D := φ (u.η 0) * ι (Q.x₀ * α + α * Q.x₀) + φ (u.η 1) * ι (Q.x₀ * β + α * Q.x₁) + φ (u.η 2) * ι (Q.x₁ * β + β * Q.x₁)
    Θ * D + D * Θ = ι (4 * (α * Q.x₀ * (Q.x₀ ^ 2 - r * Q.x₁ ^ 2) + β * Q.x₁ * (Q.x₁ ^ 2 - r * Q.x₀ ^ 2))) := by
  obtain ⟨κ, k⟩ : ∃ κ : DualNumber A →+* DualNumber E, ∀ a, (κ a).fst = ι a.fst ∧ (κ a).snd = ι a.snd :=
    ⟨.mk' ⟨⟨fun a => inl (ι a.fst) + inr (ι a.snd), by simp⟩, fun _ _ => by ext <;> simp⟩ fun _ _ => by ext <;> simp, fun _ => ⟨add_zero _, zero_add _⟩⟩
  have := congrArg snd <| h.lies (φ := (inlHom E E).comp φ) (ι := κ) ⟨inl Q.x₀ + inr α, inl Q.x₁ + inr β, 0⟩
    (fun x y => by ext <;> simp [k, (c _ _).eq]) false
  simp [point, Coeffs.source, k, pow_succ, e, two_mul] at this ⊢
  refine .trans (by simp only [add_mul]) (this.trans ?_)
  simp only [← map_mul, ← map_add, ← map_sub]; congr 1; ring

theorem exists_deriv {r w} (e : φ t = ι r) (k : w * (4 * (1 - r ^ 2)) = 1) (o : ∀ x, HasDeg T (φ x) 0) (W : HasDeg T (ι w) 0)
    (a : HasDeg T (ι Q.x₀) d) (b : HasDeg T (ι Q.x₁) d) : letI Θ := ((u.map φ).point (Q.map ι) false).η
    ∀ k, ∃ D, HasDeg T D (3 • d) ∧ (∀ Φ, (∀ x, Commute Φ (φ x)) → (∀ x, Commute Φ (ι x)) → Commute Φ D) ∧ Θ * D + D * Θ = ι (Q.x k ^ 5) := by
  have (α β) (p : HasDeg T (ι α) (d + d)) (q : HasDeg T (ι β) (d + d)) (f) (l : _ = f) : letI Θ := ((u.map φ).point (Q.map ι) false).η
      ∃ D, HasDeg T D (3 • d) ∧ (∀ Φ, (∀ x, Commute Φ (φ x)) → (∀ x, Commute Φ (ι x)) → Commute Φ D) ∧ Θ * D + D * Θ = ι f :=
    have e := (h.deriv (Q := Q) c e α β).trans (congrArg ι l)
    ⟨_, by
      simp only [map_add, map_mul]
      exact (((o _).const_mul (.add (a.mul p).cast (p.mul a).cast)).add ((o _).const_mul (.add (a.mul q).cast (p.mul b).cast))).add
        ((o _).const_mul (.add (b.mul q).cast (q.mul b).cast)),
      by exact fun Φ x y => (((x _).mul_right (y _)).add_right ((x _).mul_right (y _))).add_right ((x _).mul_right (y _)), e⟩
  have R := e ▸ o t
  have p {x y} (a : HasDeg T (ι x) d) (b : HasDeg T (ι y) d) := W.const_mul (((a.mul a).sub (R.const_mul (R.const_mul (a.mul a)))).add (R.const_mul (b.mul b)))
  have q := W.const_mul (R.const_mul (R.const_mul (a.mul b)))
  simp only [← map_mul, ← map_sub, ← map_add] at p q
  exact Fin.forall_fin_two.2 ⟨this _ _ (p a b) q _ (by rw [Pt.x_zero]; linear_combination Q.x₀ ^ 5 * k),
    this _ _ q (p b a) _ (by rw [Pt.x_one]; linear_combination Q.x₁ ^ 5 * k)⟩

theorem isPoint [IsDedekindFiniteMonoid C] (o : ∀ x, HasDeg T (φ x) 0) (P : IsPencil T (ι Q.x₀) (ι Q.x₁) d d) (f) :
    IsPoint T (φ (bif f then 0 else t)) ((u.map φ).point (Q.map ι) f) d := by
  have ⟨l₀, l₁, q⟩ := HasDeg.point o P.left P.right u f
  cases f
  · exact ⟨h.lies Q c _, P, q⟩
  have r (a b : ℤ) := (h.commute_point (φ := .id C) (ι := Int.castRingHom C) ⟨a, b, 0⟩ (fun _ _ => Int.commute_cast ..) true true _ (.inl rfl) _
    (.inr (.inl rfl))).eq
  have r₁ := r 1 0; have r₂ := r 0 1; have r₃ := r 1 1
  have X := h.x_mul_y; have Y := h.y_mul_x
  simp [point, Coeffs.target, ← Matrix.ext_iff, Matrix.mul_apply] at r₁ r₂ r₃ X Y
  have i : (u.y 0 0 * u.y 1 1 - u.y 0 1 * u.y 1 0) * (u.x 0 0 * u.x 1 1 - u.x 0 1 * u.x 1 0) = 1 := by
    linear_combination (norm := noncomm_ring) Y.1.1 + u.y 0 0 * (Y.2.2 * u.x 0 0 - Y.2.1 * u.x 0 1 + u.y 1 0 * r₁ + u.y 1 1 * (r₃ - r₁ - r₂)) -
      u.y 0 1 * (Y.2.1 * u.x 1 1 - Y.2.2 * u.x 1 0 - u.y 1 1 * r₂)
  have k (x y) (s : V) : ι y • φ x • s = φ x • ι y • s := by simp [← mul_smul, (c _ _).eq]
  have z (x) {a s} (m : s ∈ T a) : φ x • s ∈ T a := (o x).mem m
  have δ (s : V) : letI u₀ := (φ (u.x 0 0) * ι Q.x₀ + φ (u.x 1 0) * ι Q.x₁) • s; letI u₁ := (φ (u.x 0 1) * ι Q.x₀ + φ (u.x 1 1) * ι Q.x₁) • s
      letI r := φ (u.x 0 0 * u.x 1 1 - u.x 0 1 * u.x 1 0) • s
      ι Q.x₀ • r = φ (u.x 1 1) • u₀ - φ (u.x 1 0) • u₁ ∧ ι Q.x₁ • r = φ (u.x 0 0) • u₁ - φ (u.x 0 1) • u₀ := by
    constructor
    linear_combination (norm := skip) congr(φ ($r₃ - $r₁ - $r₂) • ι Q.x₀ • s + φ $r₂ • ι Q.x₁ • s); swap
    linear_combination (norm := skip) -congr(φ $r₁ • ι Q.x₀ • s)
    all_goals simp only [map_add, map_sub, map_mul, add_smul, sub_smul, mul_smul, smul_add, smul_sub, k]; abel
  generalize u.x 0 0 * u.x 1 1 - u.x 0 1 * u.x 1 0 = Δ at i δ
  generalize u.y 0 0 * u.y 1 1 - u.y 0 1 * u.y 1 0 = ε at i
  refine ⟨h.lies Q c _, (⟨l₀, l₁, fun a s m p q => ?_, fun a v m w n e => ?_, fun a s m => ?_⟩ :
    IsPencil T (φ (u.x 0 0) * ι Q.x₀ + φ (u.x 1 0) * ι Q.x₁) (φ (u.x 0 1) * ι Q.x₀ + φ (u.x 1 1) * ι Q.x₁) d d), q⟩
  · simpa [← mul_smul, ← map_mul, i] using congr(φ ε • $(P.inj a _ (z Δ m) (by simp [δ, p, q]) (by simp [δ, p, q])))
  · obtain ⟨s, l, p, q⟩ := P.glue a _ (sub_mem (z (u.x 1 1) m) (z (u.x 1 0) n)) _ (sub_mem (z (u.x 0 0) n) (z (u.x 0 1) m))
      (by simp only [add_smul, mul_smul, smul_sub, k] at e ⊢; linear_combination (norm := abel) e)
    have δ := δ (φ ε • s)
    rw [← mul_smul (φ Δ), ← map_mul, mul_eq_one_comm.1 i, map_one, one_smul, p, q] at δ
    have g (v w : V) : letI p := φ (u.x 1 1) • v - φ (u.x 1 0) • w; letI q := φ (u.x 0 0) • w - φ (u.x 0 1) • v
        φ (u.y 1 1) • p - φ (u.y 1 0) • q = v ∧ φ (u.y 0 0) • q - φ (u.y 0 1) • p = w := by
      constructor
      linear_combination (norm := skip) congr(φ $(Y.2.2) • v - φ $(Y.2.1) • w); swap
      linear_combination (norm := skip) congr(φ $(Y.1.1) • w - φ $(Y.1.2) • v)
      all_goals simp only [map_add, map_mul, map_one, map_zero, one_smul, zero_smul, add_smul, mul_smul, smul_sub]; abel
    have := g v w
    simp only [δ.1, δ.2, g] at this
    exact ⟨_, z ε l, this⟩
  · obtain ⟨v, p, w, q, rfl⟩ := P.onto a s m
    refine ⟨_, add_mem (z (u.y 1 0) q) (z (u.y 1 1) p), _, add_mem (z (u.y 0 0) q) (z (u.y 0 1) p), ?_⟩
    linear_combination (norm := skip) congr(φ $(X.1.1) • ι Q.x₀ • w + φ $(X.1.2) • ι Q.x₀ • v + φ $(X.2.1) • ι Q.x₁ • w + φ $(X.2.2) • ι Q.x₁ • v)
    simp only [map_add, map_mul, map_one, map_zero, one_smul, zero_smul, add_smul, mul_smul, smul_add, k]; abel

end Coeffs.IsIsogeny
end SteinbergRankThree.Isogeny
