import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.HermitianMatrices

noncomputable section
namespace GaussianFoundations.Points
open Herm Filter ComplexConjugate
variable {σ τ G G' : Type} [AddCommGroup G] [AddCommGroup G']

def Determinantal (χ : Herm σ → G) : Prop := ∀ N a, χ (N + square a) + χ (N - square a) = 2 • χ N

open Classical in
def Herm.deriv [Module ℂ G] (j l : σ) : (Herm σ → G) →ₗ[ℂ] Herm σ → G :=
  ∑ r : Fin 4, ((-Complex.I) ^ (r : ℕ) / 4) • LinearMap.funLeft ℂ G (· + square (Pi.single j 1 + Pi.single l (⟨0, 1⟩ ^ (r : ℕ))))

theorem Herm.deriv_apply [DecidableEq σ] [Module ℂ G] (j l : σ) (χ : Herm σ → G) (N) : Herm.deriv j l χ N =
    ∑ r : Fin 4, ((-Complex.I) ^ (r : ℕ) / 4) • χ (N + square (Pi.single j 1 + Pi.single l (⟨0, 1⟩ ^ (r : ℕ)))) := by
  simp only [Herm.deriv, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, LinearMap.funLeft_apply]; congr!

theorem Herm.deriv_comm [Module ℂ G] (j l k m : σ) (χ : Herm σ → G) : Herm.deriv j l (Herm.deriv k m χ) = Herm.deriv k m (Herm.deriv j l χ) := by
  classical
  ext N
  simp only [deriv_apply, Finset.smul_sum]; rw [Finset.sum_comm]; congr! 2; rw [smul_comm, add_right_comm]

theorem Herm.deriv_push [Finite τ] [Module ℂ G] (e : τ → σ) (j l) (χ : Herm σ → G) :
    Herm.deriv j l (fun N => χ (push e N)) = fun N => Herm.deriv (e j) (e l) χ (push e N) := by
  classical
  have := Fintype.ofFinite τ
  ext N
  simp only [deriv_apply, map_add]; congr! 4
  rw [push_eq, pull_sq]; congr 1
  simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, ← Pi.single_smul (e l) (_ ^ _ : GaussianInt)]

theorem Herm.deriv_map [Module ℂ G] [Module ℂ G'] (f : G →ₗ[ℂ] G') (j l) (χ : Herm σ → G) :
    Herm.deriv j l (fun N => f (χ N)) = fun N => f (Herm.deriv j l χ N) := by
  classical
  ext; simp [deriv_apply]

theorem Herm.deriv_eq [DecidableEq σ] [Module ℂ G] (j l : σ) (χ : Herm σ → G) (N) : Herm.deriv j l χ N =
    (1 / 4 : ℂ) • (χ (N + square (Pi.single j 1 + Pi.single l 1)) - χ (N + square (Pi.single j 1 + Pi.single l (-1)))) -
      (Complex.I / 4) • (χ (N + square (Pi.single j 1 + Pi.single l ⟨0, 1⟩)) - χ (N + square (Pi.single j 1 + Pi.single l (-⟨0, 1⟩)))) := by
  have a : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := rfl
  have b : (⟨0, 1⟩ : GaussianInt) ^ 3 = -⟨0, 1⟩ := rfl
  have c : (-Complex.I) ^ 3 = Complex.I := by simp [pow_succ]
  simp [deriv_apply, Fin.sum_univ_four, a, b, c]; module

theorem Herm.deriv_conj (j l) (χ : Herm σ → ℂ) : Herm.deriv j l (fun N => conj (χ N)) = fun N => conj (Herm.deriv l j χ N) := by
  classical
  have e (c d : GaussianInt) (h : d * c = 1 ∧ d.norm = 1) : square (Pi.single j 1 + Pi.single l d) = square (Pi.single l 1 + Pi.single j c) := by
    have := sq_smul d (Pi.single l 1 + Pi.single j c)
    rwa [smul_add, ← Pi.single_smul, ← Pi.single_smul, smul_eq_mul, smul_eq_mul, mul_one, h.1, h.2, one_smul, add_comm] at this
  ext N
  rw [deriv_eq, deriv_eq, e 1 1 (by decide), e (-1) (-1) (by decide), e (-⟨0, 1⟩) ⟨0, 1⟩ (by decide), e ⟨0, 1⟩ (-⟨0, 1⟩) (by decide)]
  simp [map_ofNat]; ring

theorem Herm.hom_eq [Fintype σ] [Module ℂ G] (f : Herm σ →+ G) (N) : f N = ∑ j, ∑ l, (N j l : ℂ) • Herm.deriv j l f 0 := by
  classical
  have e (j l c) : f (cell j l c) = (c.re : ℂ) • f (cell j l 1) + (c.im : ℂ) • f (cell j l ⟨0, 1⟩) := by rw [cell_eq]; simp [Int.cast_smul_eq_zsmul]
  have s (j l : σ) (c) : square (Pi.single j 1 + Pi.single l c) - square (Pi.single j 1 + Pi.single l (-c)) = 2 • cell j l c := by
    rw [cell, Pi.single_neg, ← sub_eq_add_neg]; linear_combination (norm := module) -sq_add_sq (Pi.single j 1) (Pi.single l c)
  have c (j l) : f (cell j l (N j l)) = (N j l : ℂ) • Herm.deriv j l f 0 + (N l j : ℂ) • Herm.deriv l j f 0 := by
    rw [e, ← N.star_eq j l]
    generalize N j l = c
    simp only [deriv_eq, zero_add, ← map_sub, s, map_nsmul, ← cell_swap l j 1, ← cell_swap l j ⟨0, 1⟩, e j l (star _), GaussianInt.toComplex_def]
    have := Complex.I_sq
    match_scalars <;> simp <;> grind
  have t : N + N = ∑ j, ∑ l, cell j l (N j l) := ext' fun a b => by rw [sum_cell]; simp
  have := congrArg f t
  simp only [map_add, map_sum, c, Finset.sum_add_distrib] at this
  rw [Finset.sum_comm (f := fun j l => (N l j : ℂ) • _)] at this
  linear_combination (norm := module) (1 / 2 : ℂ) • this

namespace Herm
variable {A : Type} [CommRing A] [Algebra ℂ A] [Fintype σ]

theorem exists_log (T : AddChar (Herm σ) A) (h : ∀ a, (T (square a) - 1) ^ 2 = 0) : ∃ f : Herm σ →+ A, (∀ a, T (square a) = f (square a) + 1) ∧
    ∀ N m, f N ^ m = 0 → T N = ∑ q ∈ .range m, (q.factorial : ℂ)⁻¹ • f N ^ q := by
  let _ : Algebra ℚ A := .compHom A (algebraMap ℚ ℂ)
  have inj {x y : A} (hx : IsNilpotent x) (hy : IsNilpotent y) (e : IsNilpotent.exp x = IsNilpotent.exp y) : x = y := by
    have nil := (Commute.all x y).isNilpotent_sub hx hy
    have one : IsNilpotent.exp (x - y) = 1 := by
      rw [sub_eq_add_neg, IsNilpotent.exp_add_of_commute (.all ..) hx hy.neg, e, hy.exp_mul_exp_neg_self]
    rw [← sub_eq_zero]
    generalize x - y = z at *
    obtain ⟨n, hn⟩ := id nil
    obtain ⟨w, hw⟩ : z ^ 2 ∣ ∑ q ∈ .range n, ((q + 1 + 1).factorial : ℚ)⁻¹ • z ^ (q + 1 + 1) :=
      Finset.dvd_sum fun q _ => dvd_smul_of_dvd _ (pow_dvd_pow _ (by omega))
    rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (n.le_add_right 2) hn), Finset.sum_range_succ', Finset.sum_range_succ', hw] at one
    refine ((Commute.all z w).isNilpotent_mul_right nil).isUnit_add_one.mul_left_eq_zero.1 ?_
    simp at one; linear_combination one
  have s (a) : IsNilpotent.exp (T (square a) - 1) = T (square a) := by simp [IsNilpotent.exp_eq_sum (h a), Finset.sum_range_succ]
  have nil (a) : IsNilpotent (T (square a) - 1) := ⟨2, h a⟩
  have ex (N) : ∃ x, IsNilpotent x ∧ IsNilpotent.exp x = T N := by
    induction N using Herm.induction with
    | zero => exact ⟨0, by simp⟩
    | add N a ih =>
      obtain ⟨x, n, e⟩ := ih
      exact ⟨_, (Commute.all ..).isNilpotent_add n (nil a), by rw [IsNilpotent.exp_add_of_commute (.all ..) n (nil a), e, s, T.map_add_eq_mul]⟩
    | sub N a ih =>
      obtain ⟨x, n, e⟩ := ih
      refine ⟨_, (Commute.all ..).isNilpotent_add n (nil a).neg, ?_⟩
      have u := (nil a).exp_mul_exp_neg_self
      rw [s] at u
      rw [← sub_add_cancel N (square a), T.map_add_eq_mul] at e
      rw [IsNilpotent.exp_add_of_commute (.all ..) n (nil a).neg, e, mul_assoc, u, mul_one]
  choose f n e using ex
  refine ⟨.mk' f fun N N' => inj (n _) ((Commute.all ..).isNilpotent_add (n N) (n N')) ?_, fun a => ?_, fun N m z => ?_⟩
  · rw [IsNilpotent.exp_add_of_commute (.all ..) (n N) (n N'), e, e, e, T.map_add_eq_mul]
  · simp [inj (n _) (nil a) ((e _).trans (s a).symm)]
  · rw [← e, IsNilpotent.exp_eq_sum (a := f N) z]; exact Finset.sum_congr rfl fun q _ => inv_natCast_smul_eq ..

theorem mul_swap {D : σ → σ → A} (h : ∀ a : σ → GaussianInt, (∑ j, ∑ l, (conj (a j : ℂ) * (a l : ℂ)) • D j l) ^ 2 = 0) :
    (∀ j (b : σ → GaussianInt), (∑ l, (b l : ℂ) • D j l) ^ 2 = 0) ∧ ∀ j l k m, D j l * D k m = -(D j m * D k l) := by
  classical
  obtain ⟨S, e⟩ : ∃ S : _ → _ → A, ∀ a b : σ → GaussianInt, S a b = ∑ j, ∑ l, (conj (a j : ℂ) * (b l : ℂ)) • D j l := ⟨_, fun _ _ => rfl⟩
  have al (a a' b) : S (a + a') b = S a b + S a' b := by simp [e, add_mul, add_smul, Finset.sum_add_distrib]
  have ar (a b b') : S a (b + b') = S a b + S a b' := by simp [e, mul_add, add_smul, Finset.sum_add_distrib]
  have sl (c : GaussianInt) (a b) : S (c • a) b = ((star c : GaussianInt) : ℂ) • S a b := by simp [e, Finset.smul_sum, smul_smul, mul_assoc]
  have sr (c : GaussianInt) (a b) : S a (c • b) = (c : ℂ) • S a b := by simp [e, Finset.smul_sum, smul_smul, mul_left_comm]
  have cancel (n : ℕ) {x : A} (h : (n + 1) * x = 0) : x = 0 :=
    (smul_eq_zero_iff_right (Nat.cast_add_one_ne_zero (R := ℂ) n)).1 (by simpa [Algebra.smul_def] using h)
  have z (a b) : S a b ^ 2 = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, algebraMap ℂ A .I = i := ⟨_, rfl⟩
    have ii : i ^ 2 = -1 := by simp [← hi, ← map_pow]
    let F (x y : ℤ) := (S a a + (x + y * i) * S a b + (x - y * i) * S b a + (x + y * i) * (x - y * i) * S b b) ^ 2
    have v (x y) : F x y = 0 := by
      rw [← h (a + (⟨x, y⟩ : GaussianInt) • b), ← e]
      simp only [al, ar, sl, sr, GaussianInt.toComplex_def, Algebra.smul_def (R := ℂ), F]; simp [hi]; ring
    have : (15 + 1) * S a b ^ 2 = 2 * (F 1 0 + F (-1) 0 - F 0 1 - F 0 (-1)) - i * (F 1 1 + F (-1) (-1) - F (-1) 1 - F 1 (-1)) := by
      simp only [F]; push_cast; clear * - ii; grind
    exact cancel 15 (by simpa [v] using this)
  have y (a b b') : S a b * S a b' = 0 := cancel 1 (by have := z a (b + b'); rw [ar] at this; linear_combination this - z a b - z a b')
  have one (j b) : S (Pi.single j 1) b = ∑ l, (b l : ℂ) • D j l := by simp [e, Pi.single_apply]
  refine ⟨fun j b => one j b ▸ z .., fun j l k m => ?_⟩
  have d (j l) : S (Pi.single j 1) (Pi.single l 1) = D j l := by simp [one, Pi.single_apply]
  have y (a) := y a (Pi.single l 1) (Pi.single m 1)
  have := y (Pi.single j 1 + Pi.single k 1)
  simp only [al, ← d] at this ⊢
  linear_combination this - y (Pi.single j 1) - y (Pi.single k 1)

omit [Fintype σ] in
theorem deriv_char [Module ℂ G] (T : AddChar (Herm σ) A) (ev : A →ₗ[ℂ] G) (x : A) (j l) :
    Herm.deriv j l (fun N => ev (T N * x)) = fun N => ev (T N * (Herm.deriv j l T 0 * x)) := by
  classical
  ext; simp [deriv_apply, T.map_add_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]

end Herm

namespace Determinantal
variable {χ χ' : Herm σ → G}

protected theorem const (c : G) : Determinantal fun _ : Herm σ => c := fun _ _ => (two_nsmul c).symm
protected theorem hom (f : Herm σ →+ G) : Determinantal f := fun _ _ => by simp [two_nsmul]
protected theorem add (h : Determinantal χ) (h' : Determinantal χ') : Determinantal fun N => χ N + χ' N := fun N a => by
  rw [nsmul_add, ← h N a, ← h' N a, add_add_add_comm]
protected theorem map (h : Determinantal χ) (f : G →+ G') : Determinantal fun N => f (χ N) := fun N a => by simpa using congrArg f (h N a)
protected theorem neg (h : Determinantal χ) : Determinantal fun N => -χ N := h.map (-.id G)
protected theorem sub (h : Determinantal χ) (h' : Determinantal χ') : Determinantal fun N => χ N - χ' N := by simpa [sub_eq_add_neg] using h.add h'.neg
protected theorem smul {R : Type} [DistribSMul R G] (h : Determinantal χ) (c : R) : Determinantal fun N => c • χ N := h.map (DistribSMul.toAddMonoidHom G c)
protected theorem sum {α : Type*} {s : Finset α} {χ : α → Herm σ → G} (h : ∀ a ∈ s, Determinantal (χ a)) : Determinantal fun N => ∑ a ∈ s, χ a N :=
  fun N a => by rw [← Finset.sum_add_distrib, Finset.smul_sum]; exact Finset.sum_congr rfl fun b m => h b m N a
protected theorem ofReal {χ : Herm σ → ℝ} (h : Determinantal χ) : Determinantal fun N => (χ N : ℂ) := h.map Complex.ofRealHom.toAddMonoidHom
protected theorem re {χ : Herm σ → ℂ} (h : Determinantal χ) : Determinantal fun N => (χ N).re := h.map Complex.reAddGroupHom
protected theorem entry (j l : σ) : Determinantal fun N => (N j l : ℂ) := fun _ _ => by simp [two_mul]
protected theorem minor (j l k m : σ) : Determinantal fun N => (N j l * N k m - N j m * N k l : ℂ) := fun _ _ => by simp; ring
theorem comp_neg (h : Determinantal χ) : Determinantal fun N => χ (-N) := fun N a => by rw [← h (-N) a]; abel_nf
theorem comp_add (h : Determinantal χ) (N') : Determinantal fun N => χ (N + N') := fun N a => by rw [← h (N + N') a]; abel_nf
theorem comp_pull [Finite τ] (h : Determinantal χ) (A : τ → σ → GaussianInt) : Determinantal fun N => χ (pull A N) := fun N a => by
  have := Fintype.ofFinite τ
  simpa [pull_sq] using h _ _
theorem comp_push [Finite τ] (h : Determinantal χ) (e : τ → σ) : Determinantal fun N => χ (push e N) := h.comp_pull _

theorem add_zsmul (h : Determinantal χ) (N a) (n : ℤ) : χ (N + n • square a) = χ N + n • (χ (N + square a) - χ N) := by
  have p : Function.Periodic (fun N => χ (N + square a) - χ N) (square a) := fun N => by
    have := h (N + square a) a
    rw [add_sub_cancel_right] at this; dsimp only; linear_combination (norm := module) this
  have s (n : ℤ) := p.zsmul n N
  simp only [add_assoc, ← add_one_zsmul] at s
  induction n with
  | zero => simp
  | succ n ih => linear_combination (norm := module) ih + s n
  | pred n ih => have := s (-n - 1); rw [sub_add_cancel] at this; linear_combination (norm := module) ih - this

theorem extrapolate (h : Determinantal χ) (N a) (n : ℕ) : χ (n • N) = 2 • χ (n • (N + square a)) - χ (n • (N + square a + square a)) := by
  have e : n • (N + square a + square a) = n • N + (2 * n : ℤ) • square a := by module
  rw [e, smul_add, ← natCast_zsmul (square a), h.add_zsmul, h.add_zsmul]; module

variable [Finite σ]

theorem _root_.GaussianFoundations.Points.Herm.extrapolate {p : Herm σ → Prop} (eff : ∀ N, Effective N → p N)
    (step : ∀ N a, p (N + square a) → p (N + square a + square a) → p N) (N) : p N := by
  have key {D} (d : Effective D) : (∀ E, Effective E → p (N + D + E)) → p N := by
    induction d with
    | zero => exact fun h => by simpa using h 0 .zero
    | add_sq a _ ih =>
      refine fun h => ih fun E e => step _ a ?_ ?_
      · convert h E e using 1; abel
      · convert h _ (e.add_sq a) using 1; abel
  obtain ⟨n, h⟩ := (eventually_effective N).exists
  exact key (Effective.one.nsmul n) fun E e => eff _ (add_comm _ N ▸ h.add e)

theorem ext (h : Determinantal χ) (h' : Determinantal χ') (e : ∀ N, Effective N → χ N = χ' N) : χ = χ' :=
  funext <| Herm.extrapolate e fun N a x y => by rw [← one_smul ℕ N, h.extrapolate N a, h'.extrapolate N a]; simp [x, y]

section
variable [Module ℂ G]

omit [Finite σ] in
protected theorem deriv (h : Determinantal χ) (j l) : Determinantal (Herm.deriv j l χ) := by
  classical
  rw [funext (deriv_apply j l χ)]; exact .sum fun _ _ => (h.comp_add _).smul _

theorem exists_char {σ : Type} [Fintype σ] {χ : Herm σ → G} (h : Determinantal χ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (T : AddChar (Herm σ) A) (ev : A →ₗ[ℂ] G) (f : Herm σ → A), (χ = fun N => ev (T N * 1)) ∧
      (∀ N, f N = ∑ j, ∑ l, (N j l : ℂ) • Herm.deriv j l T 0) ∧ (∀ a, T (square a) = f (square a) + 1) ∧
      (∀ j l k m, Herm.deriv j l T 0 * Herm.deriv k m T 0 = -(Herm.deriv j m T 0 * Herm.deriv k l T 0)) ∧
      ∀ N, ∀ m > Fintype.card σ, T N = ∑ q ∈ .range m, (q.factorial : ℂ)⁻¹ • f N ^ q := by
  classical
  obtain ⟨A, _, _, T, ev, e, z⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (T : AddChar (Herm σ) A) (ev : A →ₗ[ℂ] G),
      (∀ N, ev (T N) = χ N) ∧ ∀ a, (T (square a) - 1) ^ 2 = 0 := by
    let R := AddMonoidAlgebra ℂ (Herm σ)
    let t : AddChar (Herm σ) R := AddChar.toMonoidHomEquiv.symm (AddMonoidAlgebra.of ℂ _)
    let ev : R →ₗ[ℂ] G := (AddMonoidAlgebra.basis _ ℂ).constr ℂ χ
    have e (N) : ev (t N) = χ N := (AddMonoidAlgebra.basis _ ℂ).constr_basis ℂ χ N
    let I : Ideal R := ⟨⟨⟨{x | ∀ y, ev (y * x) = 0}, fun h h' y => by simp [mul_add, h y, h' y]⟩, by simp⟩, fun c x h y => by simpa [mul_assoc] using h (y * c)⟩
    refine ⟨R ⧸ I, inferInstance, inferInstance, (Ideal.Quotient.mk I).toMonoidHom.compAddChar t,
      (I.restrictScalars ℂ).liftQ ev fun x h => by simpa using h 1, e, fun a => ?_⟩
    suffices (t (square a) - 1) ^ 2 ∈ I by simpa using Ideal.Quotient.eq_zero_iff_mem.2 this
    suffices ev ∘ₗ .mulRight ℂ ((t (square a) - 1) ^ 2) = 0 from LinearMap.congr_fun this
    refine (AddMonoidAlgebra.basis _ ℂ).ext fun N => show ev (t N * _) = 0 from ?_
    have : t N * (t (square a) - 1) ^ 2 = t (N + square a + square a) + t N - 2 • t (N + square a) := by simp only [t.map_add_eq_mul]; ring
    rw [this, map_sub, map_nsmul, map_add, e, e, e, ← h _ a]; simp
  obtain ⟨f, s, exp⟩ := exists_log T z
  have d (j l) : Herm.deriv j l f 0 = Herm.deriv j l T 0 := by simp [Herm.deriv_eq, s]
  have lin := hom_eq f
  simp only [d] at lin
  obtain ⟨row, swap⟩ := mul_swap (D := fun j l => Herm.deriv j l T 0) fun a => by simpa [s, lin] using z a
  refine ⟨A, inferInstance, inferInstance, T, ev, f, by simp [e], lin, s, swap, fun N m l => exp N m (pow_eq_zero_of_le l ?_)⟩
  rw [lin, ← Finset.card_univ]
  generalize_proofs
  suffices ∀ s : Finset σ, (∑ j ∈ s, ∑ l, (N j l : ℂ) • Herm.deriv j l T 0) ^ (s.card + 1) = 0 from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih => rw [Finset.sum_cons]; exact (Commute.all ..).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (row j _) ih (by rw [Finset.card_cons]; omega)

theorem sub_eq {σ : Type} [Fintype σ] {χ : Herm σ → G} (h : Determinantal χ) (N a) :
    χ (N + square a) - χ N = ∑ j, ∑ l, (conj (a j : ℂ) * (a l : ℂ)) • Herm.deriv j l χ N := by
  obtain ⟨A, _, _, T, ev, f, rfl, lin, s, -⟩ := h.exists_char
  simp only [deriv_char]; simp [T.map_add_eq_mul, s, lin, mul_add, Finset.mul_sum]

theorem deriv_swap (h : Determinantal χ) (j l k m) : Herm.deriv j l (Herm.deriv k m χ) = -Herm.deriv j m (Herm.deriv k l χ) := by
  have := Fintype.ofFinite σ
  obtain ⟨A, _, _, T, ev, f, rfl, -, -, swap, -⟩ := h.exists_char
  ext; simp only [deriv_char]; simp [swap j l k m]

def _root_.GaussianFoundations.Points.Herm.along {σ : Type} [Fintype σ] (N : Herm σ) : Module.End ℂ (Herm σ → G) := ∑ j, ∑ l, (N j l : ℂ) • Herm.deriv j l

theorem taylor_of_lt {σ : Type} [Fintype σ] {χ : Herm σ → G} (h : Determinantal χ) {m} (l : Fintype.card σ < m) (N N' : Herm σ) :
    χ (N + N') = ∑ q ∈ .range m, (q.factorial : ℂ)⁻¹ • (along (G := G) N' ^ q) χ N := by
  obtain ⟨A, _, _, T, ev, f, rfl, lin, -, -, exp⟩ := h.exists_char
  have e (q : ℕ) : (along (G := G) N' ^ q) (fun N => ev (T N * 1)) = fun N => ev (T N * f N' ^ q) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ']
      generalize f N' ^ q = x
      ext; simp [along, deriv_char, lin, Finset.mul_sum, Finset.sum_mul]
  simp only [e]; simp [T.map_add_eq_mul, exp N' m l, Finset.mul_sum]

theorem taylor {σ : Type} [Fintype σ] {χ : Herm σ → G} (h : Determinantal χ) (N N' : Herm σ) :
    χ (N + N') = ∑ q ∈ .range (Fintype.card σ + 1), (q.factorial : ℂ)⁻¹ • (along (G := G) N' ^ q) χ N := h.taylor_of_lt (Nat.lt_succ_self _) N N'

end

theorem _root_.GaussianFoundations.Points.Herm.descend {p : Herm σ → Prop} (diag : ∀ n : ℕ, p (n • 1)) (step : ∀ N a, Effective N → p (N + square a) → p N)
    {N} (e : Effective N) : p N := by
  have key {D} (d : Effective D) : p (N + D) → p N := by
    induction d with
    | zero => simp
    | add_sq a d ih => exact fun h => ih (step _ a (e.add d) (by rwa [add_assoc]))
  obtain ⟨n, h⟩ := (eventually_effective (-N)).exists
  exact key h (by simpa using diag n)

theorem eq_zero [PartialOrder G] [IsOrderedAddMonoid G] (h : Determinantal χ) (low : ∀ N, Effective N → 0 ≤ χ N)
    (diag : ∀ n : ℕ, χ (n • 1) ≤ 0) (N) : χ N = 0 := by
  refine congrFun (h.ext (.const 0) fun N e => le_antisymm (descend (p := (χ · ≤ 0)) diag (fun N a e l => ?_) e) (low N e)) N
  rw [← one_smul ℕ N, h.extrapolate N a, one_smul, one_smul, sub_nonpos]
  exact (nsmul_nonpos l 2).trans (low _ ((e.add_sq a).add_sq a))

variable {χ : Herm σ → ℝ}

def _root_.GaussianFoundations.Points.Herm.DegreeLe (χ : Herm σ → ℝ) (p : ℕ) : Prop := ∀ N, (fun n : ℕ => χ (n • N)) =O[atTop] fun n => (n : ℝ) ^ p

theorem degreeLe (h : Determinantal χ) {p : ℕ} (low : ∀ N, Effective N → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, C * n ^ p ≤ χ (n • N))
    (diag : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, χ (n • 1) ≤ C * n ^ p) : DegreeLe χ p := by
  refine Herm.extrapolate (fun N e => ?_) fun N a x y => ((x.add x).sub y).congr_left fun n => by rw [h.extrapolate N a, two_nsmul]
  obtain ⟨C, u⟩ : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, χ (n • N) ≤ C * n ^ p := by
    refine descend (p := fun N => ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, χ (n • N) ≤ C * n ^ p) (fun m => ?_) (fun N a e ⟨C, u⟩ => ?_) e
    · obtain rfl | pos := m.eq_zero_or_pos
      · exact ⟨|χ 0|, (eventually_ge_atTop 1).mono fun n l => by
          simpa using (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg (χ 0)) (one_le_pow₀ (Nat.one_le_cast.2 l)))⟩
      obtain ⟨C, u⟩ := diag
      refine ⟨C * m ^ p, ((tendsto_id.atTop_mul_const' pos).eventually u).mono fun n l => ?_⟩
      rw [smul_smul]; exact l.trans_eq (by simp; ring)
    · obtain ⟨C', l⟩ := low _ ((e.add_sq a).add_sq a)
      exact ⟨2 * C - C', by filter_upwards [u, l] with n u l; rw [h.extrapolate N a, two_nsmul]; linarith⟩
  obtain ⟨C', l⟩ := low N e
  refine .of_bound (max |C'| |C|) ?_
  filter_upwards [u, l] with n u l
  simpa [max_mul_of_nonneg] using abs_le_max_abs_abs l u

theorem taylor_of_degreeLe {σ : Type} [Fintype σ] {χ : Herm σ → ℝ} (h : Determinantal χ) {p} (d : DegreeLe χ p) (N : Herm σ) :
    (χ N : ℂ) = ∑ q ∈ .range (p + 1), (q.factorial : ℂ)⁻¹ * (along (G := ℂ) N ^ q) (fun N => χ N) 0 := by
  obtain ⟨c, e⟩ : ∃ c : ℕ → ℂ, ∀ q, (q.factorial : ℂ)⁻¹ * (along (G := ℂ) N ^ q) (fun N => χ N) 0 = c q := ⟨_, fun _ => rfl⟩
  have t (n : ℕ) : (χ (n • N) : ℂ) = ∑ q ∈ .range (p + 1 + Fintype.card σ), c q * n ^ q := by
    have a : along (G := ℂ) (n • N) = (n : ℂ) • along N := by simp [along, Finset.smul_sum, mul_smul]
    rw [← zero_add (n • N), h.ofReal.taylor_of_lt (m := p + 1 + Fintype.card σ) (by omega)]
    congr! 1; simp [← e, a, smul_pow]; ring
  generalize Fintype.card σ = m at t
  induction m with
  | zero => simpa [e] using t 1
  | succ m ih =>
    simp only [← add_assoc, Finset.sum_range_succ _ (p + 1 + m)] at t
    refine ih fun n => ?_
    suffices c (p + 1 + m) = 0 by simpa [this] using t n
    have o {q} (l : q < p + 1 + m) : (fun n : ℕ => (n : ℂ) ^ q) =o[atTop] fun n => (n : ℂ) ^ (p + 1 + m) :=
      .of_norm_norm (by simpa [Function.comp_def] using (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) l).comp_tendsto tendsto_natCast_atTop_atTop)
    have b : (fun n : ℕ => (χ (n • N) : ℂ)) =O[atTop] fun n => (n : ℂ) ^ p := .of_norm_norm (by simpa using (d N).norm_norm)
    have := (b.trans_isLittleO (o (by omega))).sub (.fun_sum fun q l => (o (Finset.mem_range.1 l)).const_mul_left (c q))
    by_contra z
    simp only [t, add_sub_cancel_left, Asymptotics.isLittleO_const_mul_left_iff z] at this
    exact Asymptotics.isLittleO_irrefl ((eventually_ne_atTop 0).mono fun n h => by simp [h]).frequently this

theorem eq_const (h : Determinantal χ) (d : DegreeLe χ 0) (N) : χ N = χ 0 := by
  have := Fintype.ofFinite σ
  simpa using h.taylor_of_degreeLe d N

theorem affine (h : Determinantal χ) (d : DegreeLe χ 1) (N N') : χ (N + N') = χ N + χ N' - χ 0 := by
  have := Fintype.ofFinite σ
  have t := h.taylor_of_degreeLe d
  refine Complex.ofReal_injective ?_
  push_cast
  rw [t N, t N', t (N + N')]; simp [Finset.sum_range_succ, along, add_mul, Finset.sum_add_distrib]; ring

theorem quadratic {σ : Type} [Fintype σ] {χ : Herm σ → ℝ} (h : Determinantal χ) (d : DegreeLe χ 2) (N : Herm σ) :
    (χ N : ℂ) = χ 0 + ∑ j, ∑ l, (N j l : ℂ) * Herm.deriv j l (fun N => (χ N : ℂ)) 0 +
      (∑ j, ∑ l, ∑ k, ∑ m, (N j l : ℂ) * (N k m : ℂ) * Herm.deriv j l (Herm.deriv k m fun N => (χ N : ℂ)) 0) / 2 := by
  rw [h.taylor_of_degreeLe d N]
  have a (ψ : Herm σ → ℂ) : along N ψ = ∑ j, ∑ l, (N j l : ℂ) • Herm.deriv j l ψ := by simp [along]
  simp only [Finset.sum_range_succ, pow_two, pow_one, Module.End.mul_apply, a]
  simp [Finset.mul_sum, mul_assoc, div_eq_inv_mul]

theorem exists_hom (h : Determinantal χ) (low : ∀ N, Effective N → 0 ≤ χ N) {C : ℝ} (diag : ∀ n : ℕ, χ (n • 1) ≤ C * n) : ∃ d : Herm σ →+ ℝ, ⇑d = χ := by
  have z : χ 0 = 0 := le_antisymm (by simpa using diag 0) (low 0 .zero)
  have d := h.degreeLe (p := 1) (fun N e => ⟨0, .of_forall fun n => by simpa using low _ (e.nsmul n)⟩) ⟨C, .of_forall (by simpa using diag)⟩
  exact ⟨.mk' χ (by simpa [z] using h.affine d), rfl⟩

theorem eq_const_of_le (h : Determinantal χ) {C} (low : ∀ N, C ≤ χ N) (N) : χ N = χ 0 := by
  have s (N a) : χ (N + square a) = χ N := by
    by_contra z
    obtain ⟨n, l⟩ : ∃ n : ℤ, n * (χ (N + square a) - χ N) < C - χ N := by
      obtain l | l := (sub_ne_zero.2 z).lt_or_gt
      · exact (exists_int_gt _).imp fun _ => (div_lt_iff_of_neg l).1
      · exact (exists_int_lt _).imp fun _ => (lt_div_iff₀ l).1
    have := low (N + n • square a)
    rw [h.add_zsmul, zsmul_eq_mul] at this; linarith
  induction N using Herm.induction with
  | zero => rfl
  | add N a ih => rwa [s]
  | sub N a ih => rwa [← s _ a, sub_add_cancel]

end Determinantal
end GaussianFoundations.Points
