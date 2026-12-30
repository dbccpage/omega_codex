import Gln.GaussianModel.Ramanujan.Lattice.Plucker
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

noncomputable section

namespace RamanujanBound

open MvPolynomial Filter

variable {F : Local} {k S ι : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n d a b : ℕ} {T U : Set (Pair F k n)} {c : ι → Marked F k n → k}
  {f : Marked F k n → k} {G : MvPolynomial ι k} {m : Marked F k n}

theorem eventually_pow_mem_range {R E : Type} [CommRing R] [IsNoetherianRing R] [CommRing E] [Algebra R E] {I : Ideal R} {M : ℕ} {f : E}
    (faithful : ∀ x : E, (∀ r ∈ I ^ M, x * algebraMap R E r = 0) → x = 0) (h : ∀ r ∈ I ^ M, ∃ s ∈ I ^ (M + 1), algebraMap R E s = f * algebraMap R E r) :
    ∀ᶠ K : ℕ in atTop, ∃ r, algebraMap R E r = f ^ K := by
  let V : Submodule R E := Submodule.map (Algebra.linearMap R E) (I ^ M)
  have step : ∀ x ∈ V, f * x ∈ I • V := by
    rintro _ ⟨r, m, rfl⟩
    rw [← Submodule.map_smul'', smul_eq_mul, ← pow_succ']; exact h r m
  let φ : Module.End R V := (LinearMap.mulLeft R f).restrict fun x m => Submodule.smul_le_right (step x m)
  have act (P : Polynomial R) (x : V) : (P.aeval φ x).1 = P.aeval f * x := by
    induction P using Polynomial.induction_on generalizing x with
    | C r => simp [Algebra.smul_def]
    | add _ _ a b => simp [a, b, add_mul]
    | monomial i r ih => rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, ih]; simp [φ, mul_assoc]
  obtain ⟨P, monic, -, m, e⟩ := φ.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R I (by
    rintro _ ⟨x, rfl⟩; exact (Submodule.mem_smul_top_iff ..).2 (step x x.2))
  have z : P.aeval f = 0 := faithful _ fun r m => by simpa [e] using (act P ⟨_, r, m, rfl⟩).symm
  have low : .X ^ P.natDegree - P ∈ I.map Polynomial.C := by
    nth_rw 2 [monic.as_sum]; rw [sub_add_cancel_left]
    exact neg_mem (sum_mem fun i l => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.pow_le_self (by grind) (m i))))
  filter_upwards [eventually_ge_atTop (P.natDegree * M)] with K l
  obtain ⟨Q, m, e⟩ : ∃ Q ∈ (I ^ M).map Polynomial.C, Q.aeval f = f ^ K :=
    ⟨_, Ideal.map_pow Polynomial.C I M ▸ Ideal.mul_mem_left _ (Polynomial.X ^ (K - P.natDegree * M)) (Ideal.pow_mem_pow low M), by simp [z, ← pow_mul, ← pow_add, l]⟩
  suffices Q.aeval f ∈ V from e ▸ this.imp fun _ => And.right
  rw [Polynomial.aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    convert (Polynomial.aeval φ (.X ^ i : Polynomial R) ⟨_, _, Ideal.mem_map_C_iff.1 m i, rfl⟩).2
    rw [act]; simp [Algebra.smul_def, mul_comm]

namespace Pair

theorem isForm_eval (h : ∀ i, IsForm T a b (c i)) (g : G.IsHomogeneous d) : IsForm T (d * a) (d * b) fun m => eval (c · m) G := by
  refine (IsForm.sum (I := G.support) fun e m => ((IsForm.const (G.coeff e)).mul (IsForm.prod (I := e.support) fun i => (h i).pow (e i))).of_eq ?_ ?_).congr
    fun _ _ => by simp [eval_eq]
  all_goals simp [← g (mem_support_iff.1 m), Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]

theorem eval_component (h : ∀ i, IsForm T a b (c i)) (pos : 0 < b) (w : IsForm T (d * a) (d * b) f) (e : ∀ m, m.pair ∈ T → eval (c · m) G = f m)
    (t : m.pair ∈ T) (j : ℕ) : eval (c · m) (homogeneousComponent j G) = if d = j then f m else 0 := by
  let P : Polynomial k := ∑ j ∈ .range (G.totalDegree + 1), .monomial j (eval (c · m) (homogeneousComponent j G))
  have : P = .monomial d (f m) := Polynomial.eq_of_infinite_eval_eq _ _ <| (Set.finite_singleton 0).infinite_compl.mono fun x z => by
    obtain ⟨m', u, s, rfl⟩ := m.exists_rescale z pos
    have := e m' (s.pair ▸ t)
    rw [← G.sum_homogeneousComponent, map_sum, s.eq w.1 t] at this
    simpa [P, Polynomial.eval_finsetSum, s.eq (isForm_eval h (homogeneousComponent_isHomogeneous _ G)).1 t, ← pow_mul, mul_comm] using this
  rw [← Polynomial.coeff_monomial, ← this]
  simp +contextual [P, Polynomial.coeff_monomial, homogeneousComponent_eq_zero]

theorem exists_homogeneous (h : ∀ i, IsForm T a b (c i)) (pos : 0 < b) (w : IsForm T (d * a) (d * b) f) (e : ∀ m, m.pair ∈ T → eval (c · m) G = f m) :
    ∃ G : MvPolynomial ι k, G.IsHomogeneous d ∧ ∀ m, m.pair ∈ T → eval (c · m) G = f m :=
  ⟨_, homogeneousComponent_isHomogeneous d G, fun _ t => by simpa using eval_component h pos w e t d⟩

variable [Finite ι]

theorem eventually_eval (h : ∀ i, IsForm T a b (c i)) (pos : 0 < b) (ne : ∀ m, m.pair ∈ T → ∃ i, c i m ≠ 0) (l : 0 < d)
    (w : IsForm T (d * a) (d * b) f) (e : ∀ i, ∃ (N : ℕ) (G : _), ∀ m, m.pair ∈ T → eval (c · m) G = c i m ^ N * f m) :
    ∀ᶠ K : ℕ in atTop, ∃ G, ∀ m, m.pair ∈ T → eval (c · m) G = f m ^ K := by
  have := Fintype.ofFinite ι
  choose N G e using e
  choose G g e using fun i => exists_homogeneous (d := N i + d) h pos (((h i).pow (N i)).mul w).of_eq (e i)
  let _ := (RingHom.pi fun m : {m : Marked F k n // m.pair ∈ T} => eval (c · m)).toAlgebra
  have mem {G : MvPolynomial ι k} {i j} (g : G.IsHomogeneous i) (l : j ≤ i) : G ∈ idealOfVars ι k ^ j :=
    (mem_pow_idealOfVars_iff' ..).2 fun _ _ => g.coeff_eq_zero (by omega)
  refine (eventually_pow_mem_range (I := idealOfVars ι k) (M := ∑ i, N i + 1) (f := fun m : {m : Marked F k n // m.pair ∈ T} => f m)
    (fun x z => funext fun m => ?_) fun r m => ?_).mono fun _ ⟨G, e⟩ => ⟨G, fun m t => congrFun e ⟨m, t⟩⟩
  · obtain ⟨i, n⟩ := ne m m.2
    have : x m * eval (c · m) _ = 0 := congrFun (z _ (mem (isHomogeneous_X_pow i _) le_rfl)) m
    simpa [n] using this
  rw [pow_idealOfVars_eq_span] at m
  induction m using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ p q => obtain ⟨⟨_, p, e⟩, _, q, e'⟩ := And.intro p q; exact ⟨_, add_mem p q, by simp [e, e', mul_add]⟩
  | smul r _ _ p => obtain ⟨_, p, e⟩ := p; exact ⟨_, Ideal.mul_mem_left _ r p, by simp [e, mul_left_comm]⟩
  | mem _ p =>
    obtain ⟨x, p : x.degree = _, rfl⟩ := p
    obtain ⟨i, -, q⟩ := Finset.exists_lt_of_sum_lt (s := .univ) (f := N) (g := x) (by simp [← Finsupp.degree_eq_sum, p])
    obtain ⟨x, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 q.le)
    refine ⟨_, mem ((g i).mul (isHomogeneous_monomial (d := x) 1 rfl)) (by simp at p; omega), funext fun m => ?_⟩
    change eval (c · m) _ = f m * eval (c · m) _
    simp [monomial_single_add, e i m m.2]; ring

variable (F k ι) in
def space : Affine k F.p (ι → k) :=
  haveI := F.charP_closed k; .of (R := MvPolynomial ι k) F.p .univ aeval fun x => ⟨_, trivial, (aeval_unique x).symm⟩

theorem mem_space {f : (ι → k) → k} : f ∈ (space F k ι).ring ↔ ∃ (e : ℕ) (G : MvPolynomial ι k), ∀ x, eval x G = f x ^ F.p ^ e :=
  exists₂_congr fun _ _ => by simp

theorem coord_mem (i : ι) : (· i) ∈ (space F k ι).ring := mem_space.2 ⟨0, X i, by simp⟩

theorem Embeds.eventually_eval (h : Embeds T a b c) (pos : 0 < b) (u : Closed U) (le : U ⊆ T) (l : 0 < d) (w : IsForm U (d * a) (d * b) f) :
    ∃ e : ℕ, ∃ G, ∀ m, m.pair ∈ U → eval (c · m) G = f m ^ F.p ^ e := by
  cases isEmpty_or_nonempty (Marked F k n)
  · simp
  have chart (i) : ∀ᶠ e : ℕ in atTop, ∃ (N : ℕ) (G : _), ∀ m, m.pair ∈ U → eval (c · m) G = c i m ^ N * (f ^ F.p ^ e) m := by
    let C := h.closed (coord_mem (F := F))
    let A := C.sub.away (C.le_sub (coord_mem i))
    choose! M t e using fun x (p : x ∈ A.pts) => p.1.2 ⟨i, p.2⟩
    have r := h.reflect t fun _ _ => ⟨1, one_ne_zero, fun j => A.congr (Affine.le_away _ (C.le_sub (coord_mem j))) fun x p => by simp [e x p]⟩
    obtain ⟨g, ⟨N, g', m, e₁⟩, e₂⟩ := w.div_mem (((h.isForm i).mono le).pow d) (r.mono (B := (u r).sub) Set.inter_subset_left (u r).le_sub)
      (fun _ => And.right) fun x p => pow_ne_zero _ (e x p.1 i ▸ p.1.2)
    obtain ⟨j, G, e₃⟩ := mem_space.1 m
    filter_upwards [eventually_ge_atTop j] with _ le'
    obtain ⟨j', rfl⟩ := exists_add_of_le le'
    refine ⟨(N + 1) * F.p ^ (j + j'), (G * X i ^ ((d + 1) * F.p ^ j)) ^ F.p ^ j', fun m o => ?_⟩
    by_cases z : c i m = 0
    · simp [z]
    have p : (c · m) ∈ A.pts := ⟨⟨trivial, fun _ => ⟨m, le o, fun _ => rfl⟩⟩, z⟩
    have := (e₂ _ p (Set.mem_of_eq_of_mem (s := U) (h.inj (t _ p) (le o) (e _ p)) o :)).trans
      (w.1.div_eq (((h.isForm i).mono le).pow d).1 o (h.inj (t _ p) (le o) (e _ p)))
    simp [e₃, e₁ _ trivial p.1.2, ← (eq_div_iff (pow_ne_zero _ z)).1 this]; ring
  obtain ⟨e, chart⟩ := (eventually_all.2 chart).exists
  obtain ⟨e', G, g⟩ := ((tendsto_pow_atTop_atTop_of_one_lt F.p_prime.one_lt).eventually (Pair.eventually_eval (fun i => (h.isForm i).mono le) pos
    (fun _ o => h.ne (le o)) (mul_pos (pow_pos F.p_pos e) l) (w.pow _).of_eq chart)).exists
  exact ⟨e + e', G, fun m o => by rw [g m o, pow_add, pow_mul]; rfl⟩

end Pair

end RamanujanBound
