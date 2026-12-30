import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RealForm.WeilPolynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Positive.Realise
open Filter Polynomial Matrix
open Weights.Statement (IsFrobenius)

variable {n : Type} [Fintype n] [DecidableEq n]

theorem sum_roots (A : Matrix n n ℂ) (j : ℕ) : (A.charpoly.roots.map (· ^ j)).sum = (A ^ j).trace := by
  simpa [← toLin'_pow] using ((roots_eq_iff (.id ℂ) A.toLin' _).1 rfl j).symm

theorem trace_map_pow {R : Type} [CommRing R] (f : R →+* ℂ) (A : Matrix n n R) (j : ℕ) :
    ((A.charpoly.map f).roots.map (· ^ j)).sum = f (A ^ j).trace := by
  rw [← charpoly_map, sum_roots, ← Matrix.map_pow, AddMonoidHom.map_trace]

theorem exists_charpoly {P : ℤ[X]} (h : P.Monic) (e : P.natDegree = Fintype.card n) :
    ∃ M : Matrix n n ℤ, M.charpoly = P := by
  let b := AdjoinRoot.powerBasis' h
  let M := Algebra.leftMulMatrix b.basis (AdjoinRoot.root P)
  let i : Fin b.dim ≃ n := Fintype.equivOfCardEq (by simpa [b] using e)
  refine ⟨reindex i i M, (charpoly_reindex _ _).trans ?_⟩
  refine eq_of_monic_of_dvd_of_natDegree_le h M.charpoly_monic ?_ (by rw [charpoly_natDegree_eq_dim]; simp [b])
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
  refine Algebra.leftMulMatrix_injective b.basis ?_
  rw [← aeval_algHom_apply, map_zero]
  exact aeval_self_charpoly M

variable (m : Motive) {p : ℕ} {σ : GalQ} {P : ℤ[X]}

theorem exists_good_system : ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (S : GaussianFoundations.SlidingFunctions.System k 2),
    k.fixingSubgroup = m.V.G ∧ S.f = char m ∧ 0 < S.r ∧ ∀ p : ℕ, p.Prime → p ∉ m.V.S → S.Good p := by
  obtain ⟨C, h⟩ := rep_small m
  obtain ⟨k, _, S, G, r, e⟩ := exists_found m.V.isOpen_G (rep m) (continuous_rep m) (rep_unramified m) h
  refine ⟨k, ‹_›, S, G, funext fun σ => ?_, r ▸ Module.finrank_pos, fun p hp n => ⟨hp, (good m hp n).2.2.1, fun {σ} i => ?_⟩⟩
  · by_cases s : σ ∈ k.fixingSubgroup
    · exact (dif_pos s).trans ((e ⟨σ, s⟩ (G.le s)).1.trans (trace_rep ..))
    · exact (dif_neg s).trans (char_notMem m fun a => s (G.ge a)).symm
  · obtain ⟨s, a⟩ := rep_inertia m hp n σ i
    exact ⟨G.ge s, (e ⟨σ, G.ge s⟩ s).2 a⟩

theorem exists_system : ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (S : GaussianFoundations.SlidingFunctions.System k 2),
    k.fixingSubgroup = m.V.G ∧ ∀ σ : k.fixingSubgroup, (S.ρ σ).trace = char m σ := by
  obtain ⟨k, _, S, G, e, -⟩ := exists_good_system m
  exact ⟨k, ‹_›, S, G, fun σ => (dif_pos σ.2).symm.trans (congrFun e σ)⟩

theorem exists_isWeil (hp : p.Prime) (hS : p ∉ m.V.S) (f : IsFrobenius p σ) (s : σ ∈ m.V.G) : ∃ P, IsWeil m p σ P := by
  obtain ⟨P, eq, norm⟩ := poly_rep m hp hS f s
  have monic : P.Monic := monic_of_injective (Int.castRingHom ℚ_[2]).injective_int (eq ▸ LinearMap.charpoly_monic _)
  refine ⟨P, hp.pos, s, monic, act_eq_zero m ?_, norm, fun j => ?_⟩
  · have := LinearMap.aeval_self_charpoly (rep m ⟨σ, s⟩)
    rw [eq, ← algebraMap_int_eq, aeval_map_algebraMap] at this
    exact (aeval_algHom_apply (act m).toRingHom.toIntAlgHom _ P).symm.trans this
  obtain ⟨M, e⟩ := exists_charpoly (n := Fin P.natDegree) monic (by simp)
  have a := trace_map_pow (algebraMap ℤ ℂ) M j
  have b := (roots_eq_iff (emb.comp (algebraMap ℚ_[2] _)) (rep m ⟨σ, s⟩) _).1 (eq ▸ aroots_eq _ P) j
  rw [e] at a
  rw [← map_pow, trace_rep] at b
  exact ⟨_, (emb.comp (algebraMap ℚ_[2] _)).injective ((b.trans a).trans (map_intCast _ _).symm), a⟩

def Matches (p : ℕ) (A : Matrix n n ℂ) (σ : GalQ) : Prop := ∀ j : ℕ, ∃ u : ℤ, char m (σ ^ j) = u ∧ p ^ j * (A ^ j).trace = u

variable {m}

theorem tr_of_char (s : σ ∈ m.V.G) {u : ℤ} (h : char m σ = u) : m.tr (m.V.ρ σ) = u := Subtype.ext ((char_mem m s).symm.trans h)

namespace IsWeil
variable (h : IsWeil m p σ P)
include h

theorem charpoly_eq {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {A : Matrix n n ℂ} (k : Matches m p A σ)
    (e : ∀ j : ℕ, (B ^ j).trace = 2 * (A ^ j).trace.re) :
    (∃ u : ℤ, m.tr (m.V.ρ σ) = u ∧ p * B.trace = 2 * u) ∧ ((p : ℝ) • B).charpoly = (P * P).map (Int.castRingHom ℝ) := by
  have t (j : ℕ) : ∃ u : ℤ, char m (σ ^ j) = u ∧ p ^ j * (B ^ j).trace = 2 * u := (k j).imp fun u => And.imp_right fun b => by
    have := congrArg Complex.re b
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.intCast_re] at this
    rw [e, ← this]; ring
  refine ⟨(t 1).imp fun u k => ⟨tr_of_char h.mem (by simpa using k.1), by simpa using k.2⟩,
    Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective ?_⟩
  have monic := h.monic.mul h.monic
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic ((charpoly_monic _).map Complex.ofRealHom),
    (IsAlgClosed.splits _).eq_prod_roots_of_monic ((monic.map (Int.castRingHom ℝ)).map Complex.ofRealHom)]
  congr 2
  refine Weights.Rep.multiset_eq_of_sum_pow fun j => ?_
  obtain ⟨u, a, b⟩ := t j
  obtain ⟨v, c, d⟩ := h.trace j
  obtain rfl : u = v := Int.cast_injective (a.symm.trans c)
  rw [trace_map_pow, aroots_eq, aroots_mul monic.ne_zero, Multiset.map_add, Multiset.sum_add, d, _root_.smul_pow, trace_smul,
    smul_eq_mul, b]
  simp [two_mul]

theorem dirichlet_exists_char_pow_eq_int {d : ℕ} (one : char m 1 = d) {ε : ℝ} (pos : 0 < ε) :
    ∃ j ≥ 1, ∃ u : ℤ, d - ε ≤ u / (p : ℝ) ^ j ∧ char m (σ ^ j) = u := by
  let x (z : ℂ) : Circle := .exp z.arg
  let f (y : ℂ → Circle) : ℝ := ((P.aroots ℂ).map fun z => (y z : ℂ)).sum.re
  have c : Continuous f := Complex.continuous_re.comp (continuous_multiset_sum _ fun z _ =>
    continuous_subtype_val.comp (continuous_apply z))
  have e (j : ℕ) : ∃ u : ℤ, char m (σ ^ j) = u ∧ f (x ^ j) = u / (p : ℝ) ^ j := (h.trace j).imp fun u => And.imp_right fun b => by
    have := h.pos
    rw [eq_div_iff (by positivity), ← Complex.intCast_re, ← b, ← Complex.re_mul_ofReal, ← Multiset.sum_map_mul_right]
    congr 2
    refine Multiset.map_congr rfl fun z hz => ?_
    conv_rhs => rw [← z.norm_mul_exp_arg_mul_I, h.norm z hz]
    simp [x, mul_pow, mul_comm]
  obtain ⟨j, lt, le⟩ := (((mapClusterPt_one_atTop_pow x).frequently
    ((c.tendsto 1).eventually_const_le (sub_lt_self _ pos))).and_eventually (eventually_ge_atTop 1)).exists
  obtain ⟨u, a, b⟩ := e j
  obtain ⟨v, a', b'⟩ := e 0
  obtain rfl : v = d := Int.cast_injective (α := ℚ_[2]) (by simp [← a', one])
  exact ⟨j, le, u, by rw [← b]; simp at b'; rwa [← b'], a⟩

end IsWeil

variable (n) in
theorem exists_real : ∃ r : Matrix n n ℂ →+* Matrix (Fin (2 * Fintype.card n)) (Fin (2 * Fintype.card n)) ℝ, Function.Injective r ∧
    (∀ A, r Aᴴ = (r A)ᵀ) ∧ (∀ A, (r A).trace = 2 * A.trace.re) ∧ ∀ k l, ∃ i j, ∀ A, |r A k l| ≤ ‖A i j‖ := by
  have e : n × Fin 2 ≃ Fin (2 * Fintype.card n) := Fintype.equivFinOfCardEq (by simp [mul_comm])
  let c := (Algebra.leftMulMatrix Complex.basisOneI).toRingHom
  let s := (compRingEquiv n (Fin 2) ℝ).trans (reindexAlgEquiv ℝ ℝ e).toRingEquiv
  obtain ⟨r, inj, h⟩ : ∃ r : Matrix n n ℂ →+* Matrix _ _ ℝ, Function.Injective r ∧
      ∀ A a b, r A (e a) (e b) = !![(A a.1 b.1).re, -(A a.1 b.1).im; (A a.1 b.1).im, (A a.1 b.1).re] a.2 b.2 :=
    ⟨s.toRingHom.comp c.mapMatrix, s.injective.comp (Matrix.map_injective (Algebra.leftMulMatrix_injective Complex.basisOneI)),
      fun A a b => by simp [s, c, Algebra.leftMulMatrix_complex]⟩
  refine ⟨r, inj, fun A => Matrix.ext ?_, fun A => ?_, e.surjective.forall₂.2 fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i, j, fun A => ?_⟩⟩
  · simp [e.surjective.forall, h, Fin.forall_fin_two]
  · simp [Matrix.trace, ← e.sum_comp, h, Fintype.sum_prod_type, two_mul, Finset.sum_add_distrib]
  · fin_cases a <;> fin_cases b <;> simp [h, Complex.abs_re_le_norm, Complex.abs_im_le_norm]

end ShtukaTheory.Positive.Realise
