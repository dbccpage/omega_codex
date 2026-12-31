import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.TripodCloseness
import Gln.GaussianModel.RankTwo.Square.Crossings.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.TangentLine.Defs

noncomputable section
namespace RankTwoForms.Integers.Pascal.Matching
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Moduli GaussianFoundations.Moduli.Tripod Maass Planes Filter Topology Real
open GaussianFoundations.Integers (point)
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] (T : Tangents Q) {ε q : ℝ}

theorem tangent_close (s) (e : 0 < ε) : ∀ᶠ n : ℕ × ℕ in atTop ×ˢ atTop, ∀ x, 0 < Q.unit x → ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding (Fib x.2) Ω) (t),
    ((T.V n.1).map fun X => j (val x.2 (Θ.trNorm t X))).Close ε (((T.V n.2).map fun X => j (val x.2 (Θ.trNorm (s + t) X))).rescale (exp s)) := by
  obtain ⟨δ, d, value⟩ := close_value L e
  obtain ⟨η, p, embed⟩ := close_embed Θ.field d
  have o : 0 < min (δ * exp s) (δ / exp s) := by positivity
  filter_upwards [prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ T.close s η p, (T.near δ d).prod_mk (T.near _ o)] with n c near x u Ω _ _ j t
  have c := embed (Θ.trNorm t) (T.field _) (((T.field _).map fun _ => Θ.tr_mem (s, 0)).rescale _) c
  rw [Rough.map_rescale, Rough.map_map, (T.field n.2).map_congr fun _ => Θ.trNorm_trNorm t s] at c
  exact value (j.toPoint.comp (point x.2)) c ((near.1 x t u).map j.toEmb)
    (((near.2 x (s + t) u).rescale o (exp_pos s) (by simp [div_le_iff₀, exp_pos]) ((le_div_iff₀ (exp_pos s)).1 (by simp))).map j.toEmb)

def pascal (Λ : Levels W) (l : ℝ) (n : ℕ) : Rough L Unit := line Unit (Λ.frame (l * (n + 1))) (1 / (n + 1))

theorem eventually_unit (e : 0 < ε) (o : 0 < q) : ∀ᶠ n : ℕ in atTop, 1 / (n + 1) / q ∈ Set.Ioc 0 (ε * Nat.card Unit) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat.div_const q).eventually_le_const (u := ε * Nat.card Unit) (by simpa)).mono fun _ h => ⟨by positivity, h⟩

variable (P : IsLine W Θ.primes)
include P

theorem pascal_close (o : 0 < q) (e : 0 < ε) : ∀ᶠ n : ℕ × ℕ in atTop ×ˢ atTop, ∀ (Λ : Levels W) (p v), 0 < ord (Θ.primes.div p) v →
    ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding (Fib v) Ω), ∀ l > 0,
      ((pascal Λ l n.1).map fun X => j (val v X)).Close ε (((pascal Λ (q * l) n.2).map fun X => j (val v X)).rescale q) := by
  obtain ⟨δ, d, value⟩ := close_value L e
  obtain ⟨η, p, close⟩ := P.close δ d
  have h {q} (o : 0 < q) := (eventually_unit d o).and (eventually_unit (ε := η) p o)
  filter_upwards [(h one_pos).prod_mk (h o)] with n ⟨a, b⟩ Λ _ v u Ω _ _ j l pos
  rw [div_one] at a
  have s := Λ.scale_width (l := l * (n.1 + 1)) (by positivity); have s' := Λ.scale_width (l := q * l * (n.2 + 1)) (by positivity)
  rw [← Rough.map_rescale, show (pascal Λ (q * l) n.2).rescale q = line Unit (Λ.frame (q * l * (n.2 + 1))) (1 / (n.2 + 1) / q) by
    simp only [pascal, line, Rough.rescale, mul_div_assoc', div_mul_eq_mul_div _ q]]
  exact value (j.toPoint.comp (point v)) (close _ _ _ _ (by rw [s]; positivity) (by rw [s']; positivity) a.2 b.2 (by rw [s, s']; field_simp; simp [p.le]))
    ((P.near _ _ u δ d _ a.1).map j.toEmb) ((P.near _ _ u δ d _ b.1).map j.toEmb)

theorem exists_shift [Q.OneOrbit] (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (Λ : Levels W) (p), ∀ᵐ v ∂placesOver Θ.primes p, 0 < Q.unit (p, v) →
    0 < ord (Θ.primes.div p) v → ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding (Fib v) Ω), ∃ ω, ∀ (a) (k : ℤ),
      ((line Unit (Λ.frame (exp a)) (1 / (n + 1))).map fun X => j (val v X)).Close ε ((T.V n).map fun X => j (val v (Θ.trNorm (ω + k * log p + a) X))) := by
  obtain ⟨δ, d, H⟩ := close_of_similar e
  obtain ⟨N, late⟩ := eventually_atTop_prod_self.1 (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ (pascal_close P one_pos d).and (tangent_close T 0 d))
  filter_upwards [eventually_ge_atTop N] with n large Λ p
  filter_upwards [MeasureTheory.ae_all_iff.2 fun n : ℕ => P.period Λ p (mul_pos one_pos n.cast_add_one_pos)] with v period u o Ω _ _ j
  have pack : (⊤ : SubField Ω).HasPackings := hasPackings_of (j := j) fun ι _ _ => let ⟨_, h, n⟩ := World.exists_packing (L := L) ι
    ⟨_, GaussianFoundations.PPoint.isPacking (C := Neutral) (P := ⊤)
      ⟨fun X => val v X, le_top, by simp, fun _ _ => (val v).le_comap, fun g _ _ => val_perm v g _, fun f _ => val_map v f⟩ n h, trivial⟩
  let U (l n) := (pascal Λ l n).map fun X => j (val v X)
  let V (t n) := (T.V n).map fun X => j (val v (Θ.trNorm t X))
  have a {q l} (h : 0 < q) (k : 0 < l) : Same atTop atTop (U l) fun n => (U (q * l) n).rescale q := fun _ e => (pascal_close P h e).mono fun _ c => c Λ p v o j l k
  have b (s t) : Same atTop atTop (V t) fun n => (V (s + t) n).rescale (exp s) := fun _ e => (tangent_close T s e).mono fun _ c => c _ u j t
  replace a {q l} (h : 0 < q) (k : 0 < l) : Similar q (U l) (U (q * l)) := ⟨h, by simpa using a one_pos k, by simpa using a one_pos (mul_pos h k), a h k⟩
  replace b (s t) : Similar (exp s) (V t) (V (s + t)) := ⟨exp_pos s, by simpa using b 0 t, by simpa using b 0 (s + t), b s t⟩
  have per : Function.Periodic V (log p) := fun t => funext fun n => (T.old n).map_congr fun X m => by
    have k := Q.O.auxiliary_comparison m
    rw [← Square.OneOrbit.period u _ _ (Θ.tr_mem (t, 0) k), Θ.tr_tr p.frob _ k, Q.O.tr_eq_trNorm (_ + _) m]; rfl
  obtain ⟨q, s⟩ := Similar.exists_of_char (U := U 1) (V := V 0) pack p.2
    (by convert a (prime_pos p) one_pos using 1; funext n; dsimp only [U, pascal]; rw [mul_assoc]; exact (congrArg (Rough.map · (j ·)) (period n _)).symm)
    (by simpa [per.eq, exp_log (prime_pos p)] using b (log p) 0)
  refine ⟨-log (n + 1) - log q, fun t k => ?_⟩
  have l : 0 < exp t / (n + 1) := by positivity
  have := H (U := U (exp t / (n + 1))) (V := V (-log (n + 1) - log q + k * log p + t)) n pack ?_ fun m h =>
    have c := late n m large (large.trans h); ⟨by simpa using c.1 Λ p v o j _ l, by simpa only [exp_zero, zero_add, Rough.rescale_one] using c.2 _ u j _⟩
  · rw [← div_mul_cancel₀ (exp t) n.cast_add_one_ne_zero]; exact this
  rw [add_right_comm, per.int_mul k]
  convert ((a (inv_pos.2 l) l).trans pack (by rwa [inv_mul_cancel₀ l.ne'])).trans pack (b (-log (n + 1) - log q + t) 0) using 1
  · have := s.1; rw [exp_add, exp_sub, exp_neg, exp_log this, exp_log n.cast_add_one_pos]; field_simp
  · rw [add_zero]

end RankTwoForms.Integers.Pascal.Matching
