import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.Congruences
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.TangentLine.Defs
import Gln.GaussianModel.Foundations.Motives.Reductions.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.ConstantMaps

noncomputable section
namespace RankTwoForms.Integers.Pascal.Matching
open GaussianFoundations GaussianFoundations.Motives Maass Planes Points.Levels Lin.Sub Filter Topology Real
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply ord hasMap_diag pOnMap_diag diag_mem)

variable {τ : Scale} {L K : Lin} [Ranked K] {ι ν : Type} [Finite ι] [Finite ν] {a a' t θ ε : ℝ}

theorem abs_rk_map_sub_le (T : K.Map Unit Unit) (f : Mat ι ν) {Z Z' : K.Sub ι} (e : rk Z = rk Z') :
    |rk (Z.map f) - rk (Z'.map f)| ≤ exc ((diag ι T).image Z) Z' + (Nat.card ι + Nat.card ν) * rk T.ker := by
  have k {ι : Type} [Finite ι] (Z : K.Sub ι) : rk ((diag ι T).image Z) ≤ rk Z ∧ rk Z ≤ rk ((diag ι T).image Z) + Nat.card ι * rk T.ker := by
    have : rk (Z ⊓ (diag ι T).ker) ≤ rk (T.ker.pow ι) := rk_mono (inf_le_right.trans fun x m => by simpa [funext_iff, diag_apply, Unique.forall_iff] using m)
    rw [rk_pow] at this; constructor <;> linarith [(diag ι T).rk_exact Z, rk_nonneg (Z ⊓ (diag ι T).ker)]
  have c : (diag ν T).image (Z.map f) = ((diag ι T).image Z).map f := by
    have this (x) : diag ν T (f.app x) = f.app (diag ι T x) := by
      simp only [diag_apply]
      exact (funext (f.app_natural (.mk' (fun x => T (fun _ => x) ()) fun _ _ => congrFun (map_add T ..) _) x)).symm
    ext; simp only [Lin.Map.mem_image, Lin.Sub.mem_map, exists_exists_and_eq_and, this]
  obtain ⟨⟨a, b⟩, a', b'⟩ := And.intro (k Z) (k (Z.map f)); rw [c] at a' b'
  generalize (diag ι T).image Z = Y at a b a' b'
  rw [abs_le]; constructor <;>
    linarith [rk_le_rk_add_excess (Y.map f) (Z'.map f), rk_le_rk_add_excess (Z'.map f) (Y.map f), excess_map_le₃ f Y Z', excess_map_le₃ f Z' Y, excess_swap₂ Y Z']

def logs : AddSubgroup ℝ where
  carrier := {a | ∃ q : ℚ≥0, exp a = q}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨q, h⟩ ⟨r, k⟩ => ⟨q * r, by simp [exp_add, h, k]⟩
  neg_mem' := fun ⟨q, h⟩ => ⟨q⁻¹, by simp [exp_neg, h]⟩

theorem log_mem_logs (p : RayPrime) : log p ∈ logs := ⟨p, by simp [exp_log (prime_pos p)]⟩

theorem exists_mem_logs (l : a < a') : ∃ t ∈ logs, a < t ∧ t < a' := by
  obtain ⟨q, h, k⟩ := exists_rat_btwn (exp_lt_exp.2 l)
  have p := (exp_pos a).trans h
  lift q to ℚ≥0 using mod_cast p.le
  exact ⟨_, ⟨q, by rw [exp_log p]; simp⟩, (lt_log_iff_exp_lt p).2 h, (log_lt_iff_lt_exp p).2 k⟩

theorem exists_nat_of_logs (r : a' - a ∈ logs) : ∃ n n' : ℕ, 0 < n ∧ 0 < n' ∧ n * exp a = n' * exp a' := by
  obtain ⟨q, h⟩ := r
  refine ⟨q.num, q.den, NNRat.num_pos.2 (mod_cast (exp_pos _).trans_eq h), q.den_pos, ?_⟩
  rw [exp_sub, NNRat.cast_def, div_eq_div_iff (exp_ne_zero _) (by simp)] at h; linarith

variable [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} (O : Θ.Over) (Λ : Levels W)

variable (ν) in
structure Test where
  {ι μ : Type} [finite : Finite ι] [finite' : Finite μ]
  s : ι → Shape
  y : ι → NumberField.RingOfIntegers ClassFld
  X : L.Sub μ
  left : Mat ι ν
  right : Mat μ ν
  old : O.old.field X
  off : On Λ.sitesᶜ X

attribute [instance] Test.finite Test.finite'

namespace Test
variable {O Λ} (T : Test ν O Λ)

theorem mem : Θ.field T.X := O.auxiliary_comparison T.old

def block (a t : ℝ) : L.Sub (T.ι ⊕ T.μ) := (kernels Λ T.s T.y (exp a)).prod (Θ.trNorm t T.X)
def mat : Mat (T.ι ⊕ T.μ) ν := T.left.comp .fst + T.right.comp .snd
def sub {K : Lin} (φ : Lax L K) (a t : ℝ) : K.Sub ν := (φ (T.block a t)).map T.mat

theorem sub_eq {K : Lin} (φ : Lax L K) (a t) : T.sub φ a t = (φ (kernels Λ T.s T.y (exp a))).map T.left ⊔ (φ (Θ.trNorm t T.X)).map T.right := by
  rw [sub, block, φ.map_prod]; ext
  simp only [Lin.Sub.mem_map, Lin.Sub.mem_sup, Lin.Sub.mem_prod, exists_exists_and_eq_and]
  exact ⟨fun ⟨x, h, e⟩ => ⟨_, h.1, _, h.2, by simpa [mat] using e⟩, fun ⟨x, h, y, k, e⟩ => ⟨Sum.elim x y, ⟨h, k⟩, by simpa [mat] using e⟩⟩

theorem exists_dist_le (e : 0 < ε) : ∃ η > 0, ∀ a t t', |t - t'| ≤ η → dist (T.block a t) (T.block a t') ≤ ε :=
  (Metric.uniformContinuous_iff_le.1 (Θ.uniformContinuous_tr T.mem) ε e).imp fun _ => .imp_right fun h _ _ _ l => by
    simpa [block] using @h (_, 0) (_, 0) (by simpa [dist_eq] using l)

theorem rk_level (same : ∀ p, Θ.primes.div p = W.primes.div p) (r : a' - a ∈ logs) (t) :
    rk ((T.block a (t + a)).map T.mat) = rk ((T.block a' (t + a')).map T.mat) := by
  obtain ⟨n, n', p, p', e⟩ := exists_nat_of_logs r
  have m := Θ.tr_mem (t, 0) T.mem
  let Z := ((Θ.trNorm t T.X).map T.right).comap T.left
  have z : Θ.field Z := Θ.field.comap (Θ.field.map m)
  have o : On Λ.sitesᶜ Z := Class.comap _ (Class.map _ (Θ.on_tr (t, 0) T.mem T.off))
  have this (X Y) : exc X (Lin.Sub.comap (L := L) T.left Y) = exc (X.map T.left) Y := by
    have := rk_exact T.left (X ⊓ Y.comap T.left)
    rw [inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono T.left bot_le), map_inf_comap] at this
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact T.left X]
  have key (a) : rk ((T.block a (t + a)).map T.mat) =
      rk ((Θ.trNorm t T.X).map T.right) + rk (kernels Λ T.s T.y 1) - rk (kernels Λ T.s T.y (exp a) ⊓ Θ.trNorm a Z) := by
    rw [show (T.block a (t + a)).map T.mat = _ from T.sub_eq (Hom.id L).toLax .., ← (Θ.trNorm a).rk_eq (Θ.field.map m), rk_kernels Λ _ _ 1 (exp a),
      PHom.map_comap _ _ (Θ.field.map m), PHom.map_map _ _ m, Θ.trNorm_trNorm _ _ T.mem, add_sub_assoc, ← excess_eq_rank_sub_rank_inf₂, this, exc, add_sub_cancel]; rfl
  rw [key, key, (rk_level_le (t := (a, 0)) (t' := (a', 0)) Λ same _ _ z o p p' e).antisymm (rk_level_le Λ same _ _ z o p' p e.symm)]

variable {V : L.Div} {v : L.Place}

theorem exists_lipschitz : ∃ C, ∀ ⦃V v θ a a'⦄ (t), 0 ≤ V → 0 < ord V v → 0 < θ → a' - a ∈ logs → a ≤ a' →
    |testAt V v θ T.mat (T.block a t) - testAt V v θ T.mat (T.block a' t)| ≤ (C : ℕ) * (a' - a) := by
  have := Fintype.ofFinite T.ι
  refine ⟨Nat.card T.ι + (Nat.card (T.ι ⊕ T.μ) + Nat.card ν), fun V v θ a a' t z o pos r l => ?_⟩
  obtain ⟨n, n', p, p', e⟩ := exists_nat_of_logs r
  have q : (n' / n : ℝ) = exp (a - a') := by rw [exp_sub]; field_simp; linarith
  have le : n' ≤ n := (Nat.cast_le (α := ℝ)).1 ((div_le_one (by positivity)).1 (q.trans_le (by simpa)))
  have c := Λ.coarser (exp_pos a) p
  have c' := Λ.coarser (exp_pos a') p'; rw [← e] at c'
  let S := (Λ.frame (n * exp a)).oper Unit Unit fun _ => squeeze n n'
  have neutral : Neutral.HasMap S := Frame.neutral_op _ _ _ <| entries_operMatrix fun j _ => by
    simp only [← Polynomial.monomial_one_right_eq_X_pow, squeeze_monomial]
    rcases τ.𝒰.em fun i => j i % n < n' with h | h
    · exact ((IsPoly.one (R := W.Size 0)).2.X_pow_mul fun i => j i % n + n' * (j i / n)).congr (h.mono fun i h => by simp [h, Polynomial.monomial_one_right_eq_X_pow])
    · exact (IsPoly.zero (R := W.Size 0)).2.congr (h.mono fun i h => by simp [h])
  have on : On Λ.sites S.graph := Λ.sites_frame _ ▸ Frame.on_oper _ (isOper_squeeze ..)
  have near : exc ((diag _ S).image (T.block a t)) (T.block a' t) ≤ Nat.card T.ι * (1 - n' / n) := by
    have : (diag _ S).image (T.block a t) ≤ (coords fun i => S.image (explicit Λ (exp a) (T.s i) (datum.datumEmbedding (T.y i)))).prod (Θ.trNorm t T.X) := Lin.Map.image_le_iff.2 fun x m => by
      obtain ⟨k, m⟩ := Lin.Sub.mem_prod.1 m
      exact Lin.Map.mem_preimage.2 (Lin.Sub.mem_prod.2 ⟨mem_coords.2 fun i => Lin.Map.mem_image.2 ⟨_, mem_coords.1 k i, by simp [diag_apply]⟩,
        by simpa [Function.comp_def, diag_apply] using diag_mem (On.indep_compl on (Θ.on_tr (t, 0) T.mem T.off)).symm m⟩)
    grw [this]
    simpa [block, kernels, coords, explicit, -Finset.sum_sub_distrib] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => excess_squeeze_le c c' le (T.s i) (datum.datumEmbedding (T.y i))
  rw [testAt_eq_redAt z o pos, testAt_eq_redAt z o pos]; generalize ord V v * θ = d
  have k : rk (mapAt v d S).ker = rk S.ker := by
    rw [mapAt, Lin.Map.ker, ← (redConst v d).map_bot, ← PHom.map_preimage _ neutral (Class.bot _)]; exact (redAt v d).rk_eq _
  grw [abs_rk_map_sub_le (mapAt v d S) _ (by simpa [block] using rk_kernels ..), k, rk_ker_squeeze c c' le,
    show diag _ (mapAt v d S) = mapAt v d (diag (T.ι ⊕ T.μ) S) from (pOnMap_diag _ neutral).symm, mapAt_redAt (hasMap_diag neutral), Spec.excess_spec_le, near,
    show (1 - n' / n : ℝ) ≤ a' - a by linarith [add_one_le_exp (a - a')]]
  push_cast; linarith

theorem exists_mesh (e : 0 < ε) : ∃ η ∈ logs, 0 < η ∧ ∀ ⦃V v θ⦄ (w) ⦃t t'⦄, 0 ≤ V → 0 < ord V v → 0 < θ → t' - t ∈ logs → t' - t ∈ Set.Icc 0 η →
    |testAt V v θ T.mat (T.block (t + w) t) - testAt V v θ T.mat (T.block (t' + w) t')| ≤ ε := by
  obtain ⟨C, c⟩ := T.exists_lipschitz
  obtain ⟨δ, p, d⟩ := T.exists_dist_le (half_pos e)
  obtain ⟨δ', p', d'⟩ := exists_pos_mul_lt (half_pos e) (C : ℝ)
  obtain ⟨η, m, pos, l⟩ := exists_mem_logs (lt_min p p'); rw [lt_min_iff] at l
  refine ⟨η, m, pos, fun V v θ w t t' z o q r h => ?_⟩
  grw [abs_sub_le _ (testAt V v θ T.mat (T.block (t' + w) t)), c t z o q (by simpa) (by linarith [h.1]), abs_testAt_sub_le,
    d _ _ _ (by rw [abs_sub_comm, abs_of_nonneg h.1]; exact h.2.trans l.1.le), add_sub_add_right_eq_sub, h.2, l.2.le]
  linarith

end Test
end RankTwoForms.Integers.Pascal.Matching
