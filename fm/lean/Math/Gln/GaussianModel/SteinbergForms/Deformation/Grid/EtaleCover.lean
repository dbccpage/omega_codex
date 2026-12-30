import Gln.GaussianModel.SteinbergForms.Deformation.Grid.IntegralFunctions
import Gln.GaussianModel.SteinbergForms.Deformation.Grid.NoetherNormalisation
import Gln.GaussianModel.SteinbergRankThree.Labels.Formulas.GenericFilter
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.SmithNormalForm

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology SteinbergRankThree.Half SteinbergRankThree.Half.Vertex Module
open MvPowerSeries (coeff)
open Fintype (card)
open scoped NNReal

variable [SteinbergRankThree.Datum] {P : Type} [Leaf P] {𝕜 : Coef} {f : P → Cl} {y z : P} {t : P → Var P → Cl} {s : ℝ≥0} {τ : Var P → Cl}

structure IsCover (t : P → Var P → Cl) : Prop where
  tame (i) : (t · i) ∈ Tame P
  height_le : ∀ᶠ z in nearVertex P, height z ≤ 1 ⊔ ‖t z‖₊
  near (i j) : ∀ z ∈ region P 0, ‖coeff (.single j 1) (taylor z fun y => t y i - coord y i)‖₊ ≤ (ℓ : ℝ≥0)⁻¹

theorem mem_disc : y ∈ disc z s ↔ ‖coord y - coord z‖₊ ≤ s := pi_nnnorm_le_iff.symm

theorem mem_vertex (m : z ∈ region P 0) (l : ‖coord y - coord z‖₊ < 1) : y ∈ region P 0 :=
  disc_subset_region m (by simpa [height_eq_one m] using l) (mem_disc.2 le_rfl)

theorem Tame.coeff_le (h : f ∈ Tame P) (m : z ∈ region P 0) (α) : ‖coeff α (taylor z f)‖₊ ≤ 1 := by
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
  refine le_of_tendsto (x := 𝓝[<] 1) (f := fun r => ‖coeff α (taylor z f)‖₊ * r ^ α.degree)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun r l => ?_)
  have l : r * height z < 1 := by simpa [height_eq_one m]
  exact (h.1.choose_spec.cauchy l).1 (fun y d => Tame.le_one h (disc_subset_region m l d)) α

namespace IsCover
variable (h : IsCover t)
include h

theorem eventually_isFn : ∀ᶠ 𝕜 in atTop, ∀ i, IsFn 𝕜 (t · i) :=
  eventually_all.2 fun i => (h.tame i).1.elim fun 𝕜 h => (eventually_ge_atTop 𝕜).mono fun _ => h.mono

theorem contract (m : z ∈ region P 0) (l : ‖coord y - coord z‖₊ < 1) :
    ‖t y - t z - (coord y - coord z)‖₊ ≤ ((ℓ : ℝ≥0)⁻¹ ⊔ ‖coord y - coord z‖₊) * ‖coord y - coord z‖₊ := pi_nnnorm_le_iff.2 fun i => by
  classical
  have a := sub_mem (h.tame i) (Tame.coord i)
  have b := sub_mem a (Tame.const (Tame.le_one a m))
  refine le_of_eq_of_le (congrArg _ (by simp; ring)) ((b.1.choose_spec.cauchy (z := z) (by simpa [height_eq_one m] using l)).2 (fun α => ?_) y (mem_disc.2 le_rfl))
  obtain rfl | n := eq_or_ne α 0
  · simp [b.1.choose_spec.constantCoeff_taylor, -Pi.sub_apply]; simp
  obtain e | e := (Nat.one_le_iff_ne_zero.2 (mt α.degree_eq_zero_iff.1 n)).eq_or_lt'
  · obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff α).1 e
    rw [e, pow_one]; gcongr
    erw [((a.1.choose_spec.hasTaylor z).sub (hasTaylor_const ..)).eq, map_sub, MvPowerSeries.coeff_C]
    exact le_sup_of_le_left (by simpa [Pi.sub_def] using h.near i j z m)
  · grw [Tame.coeff_le b m, one_mul, ← le_sup_right, ← sq]; exact pow_le_pow_right_of_le_one' l.le e

theorem isometry (m : z ∈ region P 0) (l : ‖coord y - coord z‖₊ < 1) : ‖t y - t z‖₊ = ‖coord y - coord z‖₊ := by
  obtain rfl | n := eq_or_ne y z
  · simp
  have k := (h.contract m l).trans_lt (mul_lt_of_lt_one_left (nnnorm_pos.2 (sub_ne_zero.2 (coord_injective.ne n))) (max_lt (inv_lt_one_of_one_lt₀ one_lt_ell) l))
  simpa [k.le] using IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm k.ne

theorem hensel (m : z ∈ region P 0) (l : ‖τ - t z‖₊ < 1) : ∃ y, t y = τ ∧ ‖coord y - coord z‖₊ ≤ ‖τ - t z‖₊ := by
  obtain ⟨𝕜, f, a, b⟩ := (h.eventually_isFn.and ((Coef.eventually_has z).and (eventually_all.2 fun i => Coef.eventually_mem (τ i)))).exists
  let S := Set.univ.pi fun _ : Var P => {c : Cl | c ∈ 𝕜 ∧ ‖c‖ ≤ ‖τ - t z‖}
  have mem {x} : x ∈ S ↔ (∀ i, x i ∈ 𝕜) ∧ ‖x‖₊ ≤ ‖τ - t z‖₊ := by rw [pi_nnnorm_le_iff, ← forall_and]; exact Set.mem_univ_pi
  have : Nonempty P := ⟨z⟩
  choose! φ d e using fun x (k : x ∈ S) => exists_mem_disc (z := z) (by simpa [height_eq_one m] using l) (pi_nnnorm_le_iff.1 (mem.1 k).2)
  replace e (x k) : coord (φ x) = x + coord z := sub_eq_iff_eq_add.1 (funext (e x k))
  have v (x k) := mem_vertex m ((mem_disc.1 (d x k)).trans_lt l)
  have sub {x y : Var P → Cl} (p : x ∈ S) (q : y ∈ S) : x - y ∈ S := mem.2 ⟨fun i => sub_mem ((mem.1 p).1 i) ((mem.1 q).1 i),
    sub_eq_add_neg x y ▸ (IsUltrametricDist.nnnorm_add_le_max ..).trans (by simp [(mem.1 p).2, (mem.1 q).2])⟩
  have c : ContinuousOn (fun x => t (φ x)) S := LipschitzOnWith.continuousOn <| .mk_one fun x p y q => by
    have := h.isometry (y := φ x) (v y q)
    rw [e x p, e y q, add_sub_add_right_eq_sub] at this
    rw [dist_eq_norm, dist_eq_norm]; exact (this ((mem.1 (sub p q)).2.trans_lt l)).le
  obtain ⟨x, p, k⟩ := (isCompact_univ_pi fun _ => 𝕜.isCompact_le _).exists_isMinOn ⟨0, mem.2 (by simp)⟩ (c.sub (continuousOn_const (c := τ))).nnnorm
  refine ⟨φ x, by_contra fun n => ?_, mem_disc.1 (d x p)⟩
  have r : t (φ x) - τ ∈ S := sub_sub_sub_cancel_right _ τ (t z) ▸ sub
    (mem.2 ⟨fun i => sub_mem ((f i).apply_mem fun j => e x p ▸ add_mem ((mem.1 p).1 j) (a j)) ((f i).apply_mem a),
      (h.isometry m ((mem_disc.1 (d x p)).trans_lt l)).trans_le (mem_disc.1 (d x p))⟩) (mem.2 ⟨fun i => sub_mem (b i) ((f i).apply_mem a), le_rfl⟩)
  have q := sub p r
  have o := (mem.1 r).2.trans_lt l
  have := h.contract (y := φ (x - (t (φ x) - τ))) (v x p)
  rw [e _ q, e x p, add_sub_add_right_eq_sub, sub_sub_cancel_left, nnnorm_neg, sub_neg_eq_add, sub_add_sub_cancel] at this
  exact ((this o).trans_lt (mul_lt_of_lt_one_left (nnnorm_pos.2 (sub_ne_zero.2 n)) (max_lt (inv_lt_one_of_one_lt₀ one_lt_ell) o))).not_ge (k q)

theorem exists_generic (f : {z ∈ region P 0 | t z = τ}.Finite) {S : Set P} (g : S ∈ SteinbergRankThree.generic P) :
    ∃ τ', ‖τ' - τ‖₊ < 1 ∧ ∀ z ∈ region P 0, t z = τ' → z ∈ S := by
  have tri (a b c : Var P → Cl) : ‖a - c‖₊ ≤ ‖a - b‖₊ ⊔ ‖b - c‖₊ := by simpa using IsUltrametricDist.nnnorm_add_le_max (a - b) (b - c)
  obtain ⟨τ', l, r, -, k⟩ : ∃ τ', ‖τ' - τ‖₊ < 1 ∧ ∃ r ∈ Set.Ioo 0 1, ∀ z ∈ {z ∈ region P 0 | t z = τ}, ∀ y, ‖coord y - coord z‖₊ < 1 → ‖t y - τ'‖₊ ≤ r → y ∈ S := by
    refine f.induction_on_subset (motive := fun Z _ => ∃ τ', ‖τ' - τ‖₊ < 1 ∧ ∃ r ∈ Set.Ioo 0 1, ∀ z ∈ Z, ∀ y, ‖coord y - coord z‖₊ < 1 → ‖t y - τ'‖₊ ≤ r → y ∈ S) _
      ⟨τ, by simp, 2⁻¹, by norm_num [inv_lt_one_of_one_lt₀], by simp⟩ ?_
    rintro z Z ⟨m, rfl⟩ - - ⟨τ, l, r, p, k⟩
    obtain ⟨x, rfl, a⟩ := h.hensel m l
    obtain ⟨𝕜, has⟩ := (Coef.eventually_has x).exists
    obtain ⟨y, b, -, s, q, c⟩ := SteinbergRankThree.mem_generic.1 g 𝕜 x has r p.1
    have b := mem_disc.1 b
    have v := mem_vertex m (a.trans_lt l)
    have e := (h.isometry v (b.trans_lt p.2)).trans_le b
    refine ⟨t y, (tri _ _ _).trans_lt (max_lt (e.trans_lt p.2) l), r ⊓ s, ⟨lt_min p.1 q, inf_le_left.trans_lt p.2⟩,
      Set.forall_mem_insert.2 ⟨fun u i j => c (mem_disc.2 ?_), fun z m u i j => k z m u i ((tri _ _ _).trans (max_le (j.trans inf_le_left) e))⟩⟩
    rw [← h.isometry (mem_vertex v (b.trans_lt p.2)) ((tri _ _ _).trans_lt (max_lt i ?_))]
    · exact j.trans inf_le_right
    · rw [← nnnorm_neg, neg_sub]; exact (tri _ _ _).trans_lt (max_lt (b.trans_lt p.2) (a.trans_lt l))
  refine ⟨τ', l, ?_⟩
  rintro z m rfl
  rw [← nnnorm_neg, neg_sub] at l
  obtain ⟨y, e, d⟩ := h.hensel m l
  exact k y ⟨mem_vertex m (d.trans_lt l), e⟩ z (by rw [← nnnorm_neg, neg_sub]; exact d.trans_lt l) (by simp)

end IsCover

theorem Generates.exists_cover (m : z ∈ region P 0) {W} {ω : P → ℝ≥0} (h : Generates W ω) (c : ∀ i, bar (coord · i) ∈ W) (l : ∀ z, height z ≤ ω z) {E : ℝ}
    (g : ∀ᶠ n : ℕ in atTop, finrank κ ↥(W ^ n) ≤ E * n ^ card (Var P)) {q : ℕ} (p : 0 < q) (d : ℓ ∣ q) :
    ∃ t, IsCover t ∧ (∀ᶠ z in nearVertex P, ω z ^ q ≤ 1 ⊔ ‖t z‖₊) ∧
      ∀ Z : Finset P, (∀ z ∈ Z, z ∈ region P 0 ∧ ‖t z‖₊ < 1) → (∀ y ∈ Z, ∀ z ∈ Z, t y = t z) → Z.card ≤ (card (Var P)).factorial * (E * q ^ card (Var P)) := by
  classical
  obtain ⟨s, r⟩ := exists_reduces_of_growth h.fg h.one_le g
  let e := Fintype.equivFin (Var P)
  choose f a _ k using fun i => h.le (r.1 (mem_lin s i))
  replace r : Reduces (lin κ fun i => s i ^ q + bar (coord · (e.symm i))) (W ^ q) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' ((Fact.out : ℓ.Prime).two_le.trans (Nat.le_of_dvd p d))
    exact Lam.Vertex.reduces_power r fun i => le_self_pow h.one_le q.succ_ne_zero (by simpa using c _)
  obtain ⟨b, small⟩ := exists_small_fibre (E := E * q ^ card (Var P)) (h.fg.pow q)
    (((tendsto_id.const_mul_atTop' p).eventually g).mono fun n h => by rw [← pow_mul]; simpa [mul_pow, mul_assoc] using h) r
  choose x o y using fun i => exists_res (-b i)
  let u (i) : P → Cl := f (e i) ^ q + (coord · i) + fun _ => x (e i)
  have tm (i) : u i ∈ Tame P := add_mem (add_mem (pow_mem (a _) _) (Tame.coord i)) (Tame.const (o _))
  have eq (i) : bar (u (e.symm i)) + (fun _ => b i) = s i ^ q + bar (coord · (e.symm i)) := by
    rw [bar_add (add_mem (pow_mem (a _) _) (Tame.coord _)) (Tame.const (o _)), bar_add (pow_mem (a _) _) (Tame.coord _), bar_pow (a _), k]
    ext; simp [bar, y]
  have one : 1 ≤ lifted fun z => 1 ⊔ ‖(u · z)‖₊ := Submodule.one_le.2 ⟨1, one_mem _, by simp⟩
  have gr := (h.pow q).eventually_le m r <| lin_le one fun i =>
    eq i ▸ add_mem ⟨_, tm _, fun z => le_sup_of_le_right (nnnorm_le_pi_nnnorm (u · z) _), rfl⟩ (one (Submodule.algebraMap_mem _))
  have cov : IsCover fun z i => u i z := ⟨tm, gr.mono fun z => ((l z).trans (le_self_pow₀ (h.weight z) p.ne')).trans, fun i j z m => by
    have t := (a (e i)).1.choose_spec.hasTaylor z
    have der (F : MvPowerSeries (Var P) Cl) (n : ℕ) : coeff (.single j 1) (F ^ (n + 1)) = (n + 1 : ℕ) * (coeff 0 F ^ n * coeff (.single j 1) F) := by
      induction n with
      | zero => simp
      | succ n h => rw [pow_succ, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single]; simp [Finset.Nat.antidiagonal_succ, h]; ring
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 p
    rw [show (fun y => u i y - coord y i) = fun y => f (e i) y ^ (n + 1) + x (e i) by ext; simp [u]; ring, ((t.pow _).add (hasTaylor_const ..)).eq,
      map_add, der, MvPowerSeries.coeff_C, d.choose_spec]
    simp only [Finsupp.single_eq_zero, one_ne_zero, ite_false, add_zero, Nat.cast_mul, nnnorm_mul, nnnorm_pow, nnnorm_ell]
    grw [Tame.coeff_le (a _) m, Tame.coeff_le (a _) m, IsUltrametricDist.nnnorm_natCast_le_one]; simp⟩
  refine ⟨_, cov, gr, fun Z v w => ?_⟩
  have sub {a b : Cl} (p : ‖a‖₊ ≤ 1) (q : ‖b‖₊ ≤ 1) (e : res a = res b) : ‖a - b‖₊ < 1 := by
    have r : ‖a - b‖₊ ≤ 1 := ellAdicClosureIntegers.toSubring.sub_mem p q
    exact (res_eq_zero r).1 (by simpa [e] using res_add r q)
  convert small (Z.subtype (· ∈ region P 0)) (fun z m i => ?_) fun y p z q n => ?_
  · rw [Finset.card_subtype, Finset.filter_true_of_mem fun z m => (v z m).1]
  · rw [← eq, Pi.add_apply, add_eq_right]
    exact (res_eq_zero (Tame.le_one (tm _) z.2)).2 ((nnnorm_le_pi_nnnorm (u · z) _).trans_lt (v z (Finset.mem_subtype.1 m)).2)
  · contrapose! n
    have := cov.isometry (y := y.1) z.2 ((pi_nnnorm_lt_iff one_pos).2 fun i => sub (Tame.le_one (Tame.coord i) y.2 :) (Tame.le_one (Tame.coord i) z.2 :) (n _ (le_self_pow h.one_le (by omega) (c i)) :))
    rw [w y (Finset.mem_subtype.1 p) z (Finset.mem_subtype.1 q), sub_self, nnnorm_zero, eq_comm, nnnorm_eq_zero, sub_eq_zero] at this
    exact Subtype.ext (coord_injective this)

end SteinbergForms.Deform
