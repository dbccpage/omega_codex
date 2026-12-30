import Gln.GaussianModel.MaassForms.TwoLegs.Square.HighLegLimit
import Gln.GaussianModel.MaassForms.TwoLegs.Square.InducedIdeleClasses
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place pnorm primeClass)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {Z : Flow} {div : Place F → L.Div}
  {ι α : Type} {N : Cover Θ Z} {G : Subgroup Z} {V : ι → Cl F → ℝ → L.Sub Unit} {A : ι → Cl F → L.Sub Unit} {𝒰 : Ultrafilter ℕ} {π : ℕ → Cl F} {R : Set Site}
  {K : L.Sub Unit} {ε : ℝ}

theorem tendsto_excess_value (T : Finset α) {X : α → L.Sub Unit} (m : ∀ a, N.field (X a)) :
    Tendsto (fun x : PrimePlace L => exc (T.inf fun a => val x.2 (X a)) (val x.2 (T.inf X))) (likely Θ.primes) (𝓝 0) := by
  induction T using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons a T _ h =>
    have t := h.add (((N.unramified (m a) (Class.finsetInf _ (s := T) fun a _ => m a)).const_sub (dist (X a) (T.inf X))).div_const 2)
    rw [sub_self, zero_div, add_zero] at t
    refine squeeze_zero (fun _ => exc_nonneg ..) (fun x => ?_) t
    simp only [Finset.inf_cons]
    refine (excess_triangle₄ _ (val x.2 (X a) ⊓ val x.2 (T.inf X)) _).trans (add_le_add ((excess_inf_inf ..).trans (by simp)) ?_)
    rw [excess_of_ge₂ (Lax.inf_le ..)]
    simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq]
    linarith

omit [HasCopies L] in
theorem rk_translate (fl : Flows F N G fun p : ι × Cl F => V p.1 p.2) (k : N.field K) {u} (m : u ∈ G) (i) (T : Finset α) (c : α → Cl F) (z : α → Z) {s : ℝ} (p : 0 < s) :
    rk (T.inf fun a => V i (c a) s ⊔ N.act (z a) K) = rk (T.inf fun a => V i (c a) (Z.exp u * s) ⊔ N.act (z a * u) K) := by
  have v a : N.field (V i (c a) s) := fl.mem (i, c a) s p
  have d a (_ : a ∈ T) := Class.sup _ (v a) (N.act.mem (z a) k)
  rw [← (N.act u).rk_eq (Class.finsetInf _ d), PHom.map_finsetInf _ d]
  congr! 3 with a
  rw [PHom.map_sup _ (v a) (N.act.mem _ k), N.act.apply_apply _ _ k, fl.act u m (i, c a) s p]

theorem exists_low (fl : Flows F N G fun p : ι × Cl F => V p.1 p.2) (h : Factors Θ.primes div) (two : Module.finrank ℚ F = 2) {i} (b : IsBox div (V i))
    (on : ∀ c, On R (V i c 1)) (n : ℕ) (e : 0 < ε) : ∃ C ∈ fine F, ∀ {α : Type} (T : Finset α) (c : α → Cl F) (z : α → Z) {K}, N.field K → On Rᶜ K → T.card ≤ n →
      (∀ a, c a ∈ C) → ∀ᶠ 𝔭 in cofinite, (pnorm 𝔭).Prime → (∀ a ∈ T, rk (V i (c a) 1) ≤ rk (back (V i) (c a) (primeClass 𝔭)) + ε) ∧
        rk (T.inf fun a => back (V i) (c a) (primeClass 𝔭) ⊔ N.act (z a) K) ≤ rk (T.inf fun a => V i (c a) 1 ⊔ N.act (z a) K) + ε := by
  obtain ⟨η, pη, ltη⟩ := exists_pos_mul_lt e (n + 1)
  obtain ⟨δ, pδ, ltδ⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 / 2 / 2 by norm_num) n
  obtain ⟨t, pt, S, s, C⟩ := b.congruent (δ * η) (by positivity)
  refine ⟨_, C, fun {α} T c z K k o card mem => ?_⟩
  have v c : N.field (V i c 1) := fl.mem (i, c) 1 one_pos
  refine eventually_primesAbove.1 ?_
  filter_upwards [h.exists_selects (N.exists_period.and (fl.frob.and ((tendsto_excess_value T fun a => Class.sup _ (v (c a)) (N.act.mem (z a) k)).eventually_le_const pη))),
    h.split_or_inert two, eventually_primesAbove.2 s] with p ex split s 𝔭 above prime
  have deg : pnorm 𝔭 = p := by
    obtain ⟨f, -, -, e⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 above)
    exact (prime.pow_eq_iff.1 e.symm).1.symm
  replace split : Splits F p := split.elim (·.1) fun ⟨_, 𝔮, a, b⟩ => by
    rw [b, Finset.mem_singleton] at above
    exact absurd (prime.pow_eq_iff.1 (above ▸ a).symm).2 (by simp)
  obtain ⟨w, good, sel, ⟨u, per, pos⟩, frob, unr⟩ := ex 𝔭 above _ <| (measure_biUnion_finset_le T _).trans <| (T.sum_le_card_nsmul _ _ fun a _ =>
    (h.markov_val _ _ (by positivity) pη p 𝔭).trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ pη).2 (mem a 1 one_pos 𝔭 (s 𝔭 above) 1)))).trans (by
      rw [← ENNReal.ofReal_nsmul, two]; exact ENNReal.ofReal_le_ofReal (by grw [nsmul_eq_mul, card]; exact mod_cast ltδ.le))
  replace good a (m : a ∈ T) : dist (val w (V i (c a * primeClass 𝔭) 1)) (val w (V i (c a) 1)) ≤ η :=
    le_of_not_ge fun l => good (Set.mem_biUnion m ⟨sel, by simpa using l⟩)
  have mu := (frob u per pos).2 (.inl split)
  have one : Z.exp u * Real.exp (-Ideles.pos (primeClass 𝔭)) = 1 := by simp [Flow.exp, ← Real.exp_add, pos, deg]
  have cn : (T.card : ℝ) ≤ n := mod_cast card
  refine ⟨fun a m => ?_, ?_⟩
  · have := (abs_le.1 ((abs_rk_sub_le ..).trans (good a m))).1
    rw [back, ← (N.act u).rk_eq (fl.mem (i, _) _ (Real.exp_pos _)), fl.act u mu _ _ (Real.exp_pos _), one]
    simp only [Spec.rk_eq] at this ⊢
    nlinarith [n.cast_nonneg (α := ℝ)]
  simp only [back] at unr ⊢
  rw [rk_translate fl k mu i T _ z (Real.exp_pos _), one]
  set P := T.inf fun a => V i (c a * primeClass 𝔭) 1 ⊔ N.act (z a * u) K
  have sup c z : val w (V i c 1 ⊔ N.act z K) = val w (V i c 1) ⊔ val w (N.act z K) := by
    simpa using val_sup_pow (v := w) (On.indep_compl (on c) (N.act.on z k o))
  have := (excess_finsetInf_subspace_le (val w P) T fun a => val w (V i (c a) 1 ⊔ N.act (z a) K)).trans <| T.sum_le_card_nsmul _ η fun a m => by
    refine (excess_mono₃ (Lax.mono _ (Finset.inf_le m)) le_rfl).trans ?_
    rw [sup, sup, N.act.val_mul per k]
    exact (excess_sup_right_le ..).trans ((excess_le_dist₂ ..).trans (good a m))
  have l := rk_le_rk_add_excess (val w P) (val w (T.inf fun a => V i (c a) 1 ⊔ N.act (z a) K))
  simp only [Spec.rk_eq, nsmul_eq_mul] at l this
  nlinarith [(excess_triangle₄ ..).trans (add_le_add this unr)]

namespace IsLimit
variable (a : IsLimit div 𝒰 π R N V A) (h : Factors Θ.primes div)

@[reducible] def family : Family div ι N := ⟨A, a.code, a.mem, h⟩

theorem conj_mem (fl : Flows F N G fun p : ι × Cl F => V p.1 p.2) {g z c} (m : g ∈ G) (r : (z, c) ∈ (a.family h).rel) : (g * z * g⁻¹, c) ∈ (a.family h).rel := by
  wlog zero : Z.pos g = 0 generalizing g
  · exact conj_phase g z ▸ this (mul_mem (real_mem fl.index _) m) (Z.pos_phase g)
  obtain ⟨y, my⟩ := (a.family h).surjective (Ideles.real F 1)
  have key i {z c} (r : (z, c) ∈ (a.family h).rel) : N.act (z * g) (A i 1) = N.act (g * z) (A i 1) := by
    have := commutes_of_consistent (J := (a.family h).rel.map (.fst ..)) (g := g⁻¹) ⟨_, my, rfl⟩ (by simp [((a.family h).mem_rel.1 my).1]) (a.mem i 1) (a.on i)
      (fun ε e => ?_) ⟨_, r, rfl⟩
    · simpa [a.mem] using congrArg (N.act z ·) this
    obtain ⟨K, k, o, s, lim⟩ := a.kernels {i} ε e
    refine ⟨K, k, o, fun T => ((s i (by simp)).consistent k.mem (a.mem i 1) Subtype.val T).trans_eq ?_⟩
    have (u : (a.family h).rel.map (.fst ..)) : ∃ c, N.act u (A i 1) = A i c := u.2.elim fun p e => ⟨p.2, e.2 ▸ (a.family h).act_one e.1 i⟩
    choose c eq using this
    simp only [eq]
    refine tendsto_nhds_unique ((lim i T c _).congr fun n => ?_) (lim i T c _)
    simpa [back, Flow.exp, zero] using rk_translate fl k.mem (inv_mem m) i T (c · * π n) Subtype.val (Real.exp_pos (-Ideles.pos (π n)))
  refine ⟨by simpa using r.1, fun i d => ?_⟩
  obtain ⟨w, s⟩ := (a.family h).surjective d
  have := congrArg (N.act (z * g⁻¹) ·) (key i s)
  have e := congrArg (N.act g⁻¹ ·) (@key i (w * z) (d * c) (mul_mem s r))
  change N.act _ (A i d) = A i (d * c)
  rw [← show _ = A i d from (a.family h).act_one s i, ← show N.act (w * z) (A i 1) = A i (d * c) from (a.family h).act_one (mul_mem s r) i]
  simp only [Acts.apply_apply, a.mem, mul_assoc, mul_inv_cancel, mul_one] at this e ⊢
  rw [this, e]

theorem exists_legs {𝔭 : ℕ → Place F} (a : IsLimit div 𝒰 (fun m => primeClass (𝔭 m)) R N V A) (h : Factors Θ.primes div) (prime : ∀ m, (pnorm (𝔭 m)).Prime)
    (far : Tendsto 𝔭 𝒰 cofinite) (fl : Flows F N G fun p : ι × Cl F => V p.1 p.2) (two : Module.finrank ℚ F = 2) (b : ∀ i, IsBox div (V i))
    (on : ∀ i c, On R (V i c 1)) (I : Finset ι) (e : 0 < ε) : ∃ K, N.field K ∧ rk K < 1 ∧ On Rᶜ K ∧ ∀ i ∈ I, ∃ S, N.field S ∧
      ∀ᶠ c in fine F, ∀ z, (z, c) ∈ (a.family h).rel → dist (S ⊔ N.act z K) (V i c 1 ⊔ N.act z K) ≤ ε * (1 - rk K) := by
  obtain ⟨δ, p, one, lt⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ ≤ ε / 7 := ⟨min 1 (ε / 7), by positivity, by simp⟩
  obtain ⟨K, k, o, s, lim⟩ := a.kernels I (δ ^ 2 / 2) (by positivity)
  have μ := sub_pos.2 k.rk_lt
  refine ⟨K, k.mem, k.rk_lt, o, fun i m => ?_⟩
  obtain ⟨n, big⟩ := exists_lt_nsmul (show 0 < δ ^ 2 * (1 - rk K) by positivity) 1
  obtain ⟨C, mC, low⟩ := exists_low fl h two (b i) (on i) (n + 1) (ε := δ ^ 2 / 2) (by positivity)
  let α := {p : Z × Cl F // p ∈ (a.family h).rel ∧ p.2 ∈ C}
  replace low (T : Finset α) l := (far.eventually (low T (·.1.2) (·.1.1) k.mem o l (·.2.2))).mono fun m k => k (prime m)
  have : Consistent K (δ ^ 2) (rk (A i 1)) fun p : α => V i p.1.2 1 ⊔ N.act p.1.1 K := fun T => by
    obtain l | l := le_total T.card n
    · have x := (s i m).consistent k.mem (a.mem i 1) (fun p : α => p.1.1) T
      have y := le_of_tendsto (lim i T (·.1.2) (·.1.1)) ((low T (by omega)).mono fun _ => And.right)
      simp only [fun p : α => show _ = A i _ from (a.family h).act_one p.2.1 i] at x
      linarith [show 0 ≤ T.card * (δ ^ 2 * (1 - rk K)) by positivity]
    · refine le_trans ?_ (rk_nonneg _)
      grw [nsmul_eq_mul, l] at big
      linarith [rk_le_one (A i 1), sq_nonneg δ]
  obtain ⟨S, t, mS, d⟩ := this.interpolate (k.mono (half_le_self (by positivity))) o (fun p => fl.mem (i, _) 1 one_pos) p one
  refine ⟨S, mS, ?_⟩
  filter_upwards [mC, tendsto_comap.eventually_ge_atTop t] with c mc l z r
  refine (d ⟨(z, c), r, mc⟩ (l.trans_eq r.1.symm) (on i c) ?_).trans (by nlinarith)
  have := ge_of_tendsto ((a.tendsto_rk i c).add_const _) ((low {⟨(z, c), r, mc⟩} (by simp)).mono fun _ k => k.1 _ (Finset.mem_singleton_self _))
  have e : rk (A i c) = rk (A i 1) := (a.family h).rk_eq i c
  dsimp only at this ⊢
  nlinarith

end IsLimit
end Maass.Legs.Square
