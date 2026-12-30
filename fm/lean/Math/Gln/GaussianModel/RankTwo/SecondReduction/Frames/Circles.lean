import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Existence
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.LatticesInPieces
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Torsion

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory RankTwoForms.Integers.Orbits Lin.Sub

theorem exists_other_pieces {K : Lin} [Tensor K] {S} {T : K.Sub (Unit ⊕ Unit)} (o : On S T) : ∃ (U V : K.Sub (Unit ⊕ Unit)) (c : ℝ), On S U ∧ On S V ∧
    ∀ A, rk (T.relImage A) + rk (U.relImage A) + rk (V.relImage A) = rk A + c := by
  have a (X A : K.Sub Unit) : (ker (.fst - .snd) ⊓ X.comap .fst : K.Sub (Unit ⊕ Unit)).relImage A = A ⊓ X := by ext; simp [Lin.Sub.Rel, sub_eq_zero]; eta_reduce; simp
  have b (X A : K.Sub Unit) : (X.comap (.snd - .fst) : K.Sub (Unit ⊕ Unit)).relImage A = A ⊔ X := by ext; simp [Lin.Sub.Rel, Lin.Sub.mem_sup, ← eq_sub_iff_add_eq']
  refine ⟨ker (.fst - .snd) ⊓ (T.comap .inl).comap .fst, (T.map .fst).comap (.snd - .fst), rk (T.comap .inr) + rk (T.map .fst), by sites, by sites, fun A => ?_⟩
  rw [a, b]
  linarith [GaussianFoundations.rk_relImage (R := T) (X := A), rk_sup_add_inf A (T.map .fst)]

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] {P : F.Chart} {B : Bounds} {η : ℝ}
  {x : Integers.Orbits.Row ℕ P.low} (pt : ∀ k i, x.pt k i = k * intEmb (F.p i.1).gen / P.c i.1)
include pt

theorem Polys.System.sum_posPart_le {A} (h : P.System A B) {D : ℕ →₀ ℝ} {c ε M : ℝ} (p : 0 ≤ c) (t : Thin ε D) (m : mass D ≤ M) (g) :
    c * ∑ k ∈ D.support, D k * (1 - rank A g - rk (A (F.fixed g k)))⁺ ≤ P.torsion ℕ (c * ε) (c * M) A g := by
  classical
  let E := c • D.filter fun k => 0 ≤ 1 - rank A g - rk (A (F.fixed g k))
  have s : E.support ⊆ D.support := Finsupp.support_smul.trans (Finset.filter_subset ..)
  have i (k) : E k ∈ Set.Icc 0 (c * D k) := by have := mul_nonneg p (t k).1; simp only [E, Finsupp.smul_apply, Finsupp.filter_apply]; split <;> simpa
  have t' : Thin (c * ε) E := fun k => ⟨(i k).1, by grw [(i k).2, (t k).2]⟩
  have a := x.count_le (A := fun k => A (F.fixed g k)) (D := E) (Chart.rank_nonneg h g) (mass_nonneg t'.nonneg)
  grw [x.count_of_mass_le (fun _ => h.off _) t'.nonneg le_rfl, Chart.le_torsion (M := c * M) h (Chart.collision_fixed h pt t'.nonneg g) t'
    (by grw [mass_eq_sum s, ← m, mass, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => (i k).2)] at a
  rw [← sub_le_iff_le_add', mass_eq_sum s, Finset.sum_subset s (by simp +contextual), Finset.mul_sum, ← Finset.sum_sub_distrib] at a
  refine le_of_eq_of_le ((Finset.mul_sum ..).trans (Finset.sum_congr rfl fun k _ => ?_)) a
  simp only [E, Finsupp.smul_apply, Finsupp.filter_apply, posPart_eq_ite, smul_eq_mul]; split <;> ring

theorem Polys.System.circles {A r T} (h : P.System A B) (e : ∀ z, rk (A z) = r) (o : On P.low.sitesᶜ (T : F.K.Sub (Unit ⊕ Unit))) :
    x.Circles (fun g (θ : Adele) k => T.relImage (A (F.fixed (g * slide θ) k))) (rank fun z => T.relImage (A z)) B.b := by
  have k := h.relImage o
  refine ⟨Chart.circle k pt, fun M => (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (B.piece.order_pos M one_pos))).mono
    fun _ l _ t m => Chart.integral_fixed k pt one_pos (t.mono l) m, fun M η p => ?_⟩
  obtain ⟨U, V, s, u, v, sum⟩ := exists_other_pieces o
  obtain ⟨u, v⟩ := And.intro (h.relImage u) (h.relImage v)
  obtain ⟨c, q, big⟩ : ∃ c > 0, c * η = 3 * (B.b + 1) := ⟨_, div_pos (by linarith [B.b_nonneg]) p, div_mul_cancel₀ _ p.ne'⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos (B.piece.order_pos (c * M) one_pos) q)] with ε l D t m g θ₀
  have z := mul_nonneg q.le ((mass_nonneg t.nonneg).trans m)
  let f (A) (θ : Adele) := P.torsion ℕ (B.piece.order (c * M) 1) (c * M) A (g * slide (θ₀ + θ))
  have i {A} (h : P.System A B.piece) : IntegrableOn (f A) (Adele.cell 1) :=
    ((Chart.continuous_torsion h z).comp (by fun_prop)).onCell
  have j {A} (h : P.System A B.piece) : ∫ θ in Adele.cell 1, f A θ ≤ B.b + 1 := Chart.integral_torsion h z one_pos g θ₀
  have le {A} (h : P.System A B.piece) (θ : Adele) := h.sum_posPart_le pt q.le (t.mono l.2.le) m (g * slide (θ₀ + θ))
  have lim := ((Chart.system_rk k g).add (Chart.system_rk u g)).add (Chart.system_rk v g)
  simp only [sum, e, tendsto_const_nhds_iff] at lim
  have := integral_mono ((((Chart.circle k pt g).continuous_totalRankDeviation t.nonneg).const_mul c).onCellAt θ₀)
    (((i k).add (i u)).add (i v)) fun θ => by
      have := add_le_add_three (le k θ) (le u θ) (le v θ)
      simp only [mul_div_cancel₀ _ q.ne', Chart.rank_lower k, Chart.rank_lower u, Chart.rank_lower v, ← mul_add, ← Finset.sum_add_distrib] at this
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (t k).1) q.le) this
      have s := sum (A (F.fixed (g * slide (θ₀ + θ)) k))
      have a (a b c : ℝ) (e : a + b + c = 0) : |a| ≤ a⁺ + b⁺ + c⁺ := abs_le.2 <| by
        constructor <;> linarith only [e, le_posPart a, le_posPart b, le_posPart c, posPart_nonneg a, posPart_nonneg b, posPart_nonneg c]
      rw [dist_comm]; exact a _ _ _ (by rw [e] at s; linarith)
  rw [integral_const_mul, integral_add' ((i k).add (i u)) (i v), integral_add' (i k) (i u)] at this
  exact le_of_mul_le_mul_left (by linarith [j k, j u, j v]) q

end RankTwoForms.Points.Far
