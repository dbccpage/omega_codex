import Gln.GaussianModel.RankTwo.Automorphic.Covers.Main
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Statement
import Gln.GaussianModel.RankTwo.Automorphic.TensorProducts.CommonCover
import Gln.GaussianModel.RankTwo.Automorphic.TensorProducts.Irreducible
import Gln.GaussianModel.RankTwo.Automorphic.TensorProducts.Statement

namespace Automorphic
open Filter Finset RankTwoForms.Statement
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]

theorem roots_of_traces (u : U 2) (α β : ℂ) (h : ∀ n : ℕ, (u ^ n).1.trace = α ^ n + β ^ n) : u.1.trace = α + β ∧ u.1.det = α * β := by
  have a := h 1
  have b := h 2
  simp only [sq u, pow_one, Submonoid.coe_mul, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at a b ⊢
  exact ⟨a, by linear_combination (congr($a ^ 2) - b) / 2⟩

theorem isChar_prod {ι : Type} {d : ι → ℕ} {χ : ι → G → ℂ} (h : ∀ i, IsChar (d i) (χ i)) (S : Finset ι) : IsChar (∏ i ∈ S, d i) (∏ i ∈ S, χ i) := by
  induction S using cons_induction with
  | empty => exact isChar_one
  | cons i S _ k => simpa only [prod_cons] using (h i).mul k

theorem powers_of_tensors {f : Eigenform F} (h : Tensors fun _ : Fin 1 => f) : f.Powers := fun m => by
  obtain ⟨L, poles, d, p, z⟩ := h fun _ => m
  refine ⟨L, poles, d, fun s l => ?_, z⟩
  refine ((Equiv.subtypeEquivRight fun _ => (forall_const _).symm).hasProd_iff.2 (p s l)).congr_fun fun v => ?_
  exact (prod_range _).trans (Fintype.prod_equiv (Equiv.funUnique (Fin 1) _).symm _ _ (by simp))

variable [HasUnitarity] [HasStandard] [HasSaving] [HasFourth] [Known.RankinSelberg]

namespace Weil
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (W : Weil F G)

def HasRoots (χ : G → ℂ) (f : Eigenform F) : Prop := ∀ᶠ v in cofinite, ∀ k : ℕ, χ (W.Fr v ^ k) = f.α v ^ k + f.β v ^ k

theorem hasRoots {χ : G → ℂ} {f : Eigenform F} (h : IsChar 2 χ) (e : ∀ᶠ v in degOne F, χ (W.Fr v) = f.α v + f.β v) :
    W.HasRoots χ f ∧ f.Riemann ∧ f.Ramanujan := by
  obtain ⟨A, k⟩ := HasTempered.out W h
  have a : Agrees A f := by
    refine A.agrees (fun ψ => ?_) (e.mono fun v e => e.symm.trans (by simpa using k v 1))
    obtain ⟨θ, c, e⟩ := W.hecke ψ
    refine (HasTempered.out W (h.mul c)).imp fun B b => e.mono fun v e => ?_
    have x (n : ℕ) : B.α v ^ n + B.β v ^ n = (A.α v ^ n + A.β v ^ n) * ψ.χ v.asIdeal ^ n := by rw [← b, ← k, ← e, ← c.map_pow]; rfl
    exact ⟨by linear_combination x 1, by linear_combination (congr($(x 1) ^ 2) - x 2) / 2⟩
  refine ⟨Eventually.mono a fun v a j => ?_, a.riemann, a.ramanujan⟩
  obtain e | e : A.α v = f.α v ∧ A.β v = f.β v ∨ A.α v = f.β v ∧ A.β v = f.α v := by clear * - a; grind
  all_goals simp only [k, e, add_comm]

theorem tensors {χ : Fin n → G → ℂ} {f : Fin n → Eigenform F} (h : ∀ i, IsChar 2 (χ i)) (roots : ∀ i, W.HasRoots (χ i) (f i))
    (unit : ∀ i, (f i).Ramanujan) : Tensors f := fun m => by
  choose θ k sym using fun i => Curve.exists_symmetric (h i) (m i)
  refine W.riemann (isChar_prod k univ) _ (fun v (j : ∀ i, Fin (m i + 1)) => ∏ i, (f i).α v ^ (j i : ℕ) * (f i).β v ^ (m i - j i))
    (fun v o j => by simp [fun i => unit i v (o i)]) ((eventually_all.2 fun i => Primes.eventually_level (f i)).and ?_)
  filter_upwards [eventually_all.2 roots] with v r k
  rw [Finset.prod_apply, prod_congr rfl fun i _ => sym i _ _ _ (r i k) (by simp only [← pow_mul, r])]
  simp only [Automorphic.sym, sum_range, Fintype.prod_sum, ← prod_pow]
  congr! 2; ring

end Weil

open GaussianFoundations GaussianFoundations.Integers RayClassTheory in
theorem claims_of_traces {τ : Maass.Scale} {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {W : Maass.AllFields τ L} {Γ : Ground W}
    {emb : F →+* Motives.Qbar} {f : Fin n → Eigenform F} (h : ∀ i, IsTrace Γ.Θ (primeDiv W emb) 2 ((f i).α + (f i).β)) :
    (∀ i, (f i).Riemann ∧ (f i).Ramanujan) ∧ Tensors f ∧ HasGalois f := by
  obtain ⟨Z, N, P, h⟩ := exists_common h
  choose χ h e using h
  obtain ⟨G, _, _, _, _, _, V, q, -, pos, per, fr⟩ := exists_weil P
  have k i := (h i).comp q.toMonoidHom q.continuous
  choose roots claims using fun i => V.hasRoots (f := f i) (k i) (degOne_iff.2 (((e i).and fr).mono fun v e => ((h i).eq_of_isConj e.2).trans e.1))
  choose ρ c tr using fun i => isChar_iff.1 (h i)
  refine ⟨claims, V.tensors k roots fun i => (claims i).2, L, inferInstance, inferInstance, inferInstance, inferInstance, Γ.Θ, _, Z, N, P.S,
    fun i => ⟨ρ i, c i⟩, P.factors, P.lie, P.isOpen, P.index, fun i _ s => ?_, ?_⟩
  · exact V.irreducible ((ρ i).comp q.toMonoidHom) ((c i).comp q.continuous) (fun _ => s _) (f i)
      (Eventually.mono (roots i) fun v r => by simpa [tr] using r 1)
  filter_upwards [per, tendsto_fst_likely.eventually (Maass.Legs.eventually_primesAbove.2 (eventually_all.2 roots))] with x per r v s
  obtain ⟨u, j, m⟩ := per v s
  refine ⟨u, m, (pos_of_isConj (P.S.subtype.map_isConj j)).trans ((pos _).trans (V.pos_Fr v)), fun i => roots_of_traces (ρ i u) _ _ fun n => ?_⟩
  rw [← map_pow, tr, ← (h i).eq_of_isConj (j.pow n), ← map_pow]; exact r v s.mem i n

end Automorphic
