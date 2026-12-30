import Gln.GaussianModel.SteinbergRankThree.Line.Legs.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.Square.Main

noncomputable section
namespace SteinbergRankThree.Line.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory Maass Maass.Legs Maass.Legs.Square
open GaussianFoundations.Ideles (Place pnorm primeClass)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow}
  {div : Place F → L.Div} {ι α : Type} {N : Cover Θ Z} {G : Subgroup Z} {B : SteinbergRankThree.Artin Z F} {V : ι → Cl F → ℝ → L.Sub Unit} {A : ι → Cl F → L.Sub Unit}
  {𝒰 : Ultrafilter ℕ} {R : Set Site} {K : L.Sub Unit} {ε : ℝ}

omit [Sheaves L] [Places L] [HasCopies L] in
theorem rk_translate (fl : Flows N G fun p : ι × Cl F => V p.1 p.2) (k : N.field K) {u} (m : u ∈ G) (i) (T : Finset α) (c : α → Cl F) (z : α → Z) {s : ℝ} (p : 0 < s) :
    rk (T.inf fun a => V i (c a) s ⊔ N.act (z a) K) = rk (T.inf fun a => V i (c a) (Z.exp u * s) ⊔ N.act (z a * u) K) := by
  have v a : N.field (V i (c a) s) := fl.mem (i, c a) s p
  have d a (_ : a ∈ T) := Class.sup _ (v a) (N.act.mem (z a) k)
  rw [← (N.act u).rk_eq (Class.finsetInf _ d), PHom.map_finsetInf _ d]
  congr! 3 with a
  rw [PHom.map_sup _ (v a) (N.act.mem _ k), N.act.apply_apply _ _ k, fl.act u m (i, c a) s p]

theorem exists_low (law : B.IsTrue N div) (fl : Flows N B.group fun p : ι × Cl F => V p.1 p.2) {i} (b : IsBox div (V i))
    (on : ∀ c, On R (V i c 1)) (n : ℕ) (e : 0 < ε) : ∃ C ∈ fine F, ∀ {α : Type} (T : Finset α) (c : α → Cl F) (z : α → Z) {K}, N.field K → On Rᶜ K → T.card ≤ n →
      (∀ a, c a ∈ C) → ∀ᶠ 𝔭 in cofinite, (pnorm 𝔭).Prime → (∀ a ∈ T, rk (V i (c a) 1) ≤ rk (back (V i) (c a) (primeClass 𝔭)) + ε) ∧
        rk (T.inf fun a => back (V i) (c a) (primeClass 𝔭) ⊔ N.act (z a) K) ≤ rk (T.inf fun a => V i (c a) 1 ⊔ N.act (z a) K) + ε := by
  have h := law.factors
  have : 0 < Module.finrank ℚ F := Module.finrank_pos
  obtain ⟨η, pη, ltη⟩ := exists_pos_mul_lt e (n + 1)
  obtain ⟨δ, pδ, ltδ⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 / Module.finrank ℚ F / 2 by positivity) n
  obtain ⟨t, pt, S, s, C⟩ := b.congruent (δ * η) (by positivity)
  refine ⟨_, C, fun {α} T c z K k o card mem => ?_⟩
  have v c : N.field (V i c 1) := fl.mem (i, c) 1 one_pos
  refine eventually_primesAbove.1 ?_
  filter_upwards [h.exists_selects (N.exists_period.and ((law.frobenius one_ne_zero).and
    ((tendsto_excess_value T fun a => Class.sup _ (v (c a)) (N.act.mem (z a) k)).eventually_le_const pη))), eventually_primesAbove.2 s] with p ex s 𝔭 above prime
  have deg : pnorm 𝔭 = p := by
    obtain ⟨f, -, -, e⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 above)
    exact (prime.pow_eq_iff.1 e.symm).1.symm
  obtain ⟨w, good, sel, ⟨u, per, pos⟩, frob, unr⟩ := ex 𝔭 above _ <| (measure_biUnion_finset_le T _).trans <| (T.sum_le_card_nsmul _ _ fun a _ =>
    (h.markov_val _ _ (by positivity) pη p 𝔭).trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ pη).2 (mem a 1 one_pos 𝔭 (s 𝔭 above) 1)))).trans (by
      rw [← ENNReal.ofReal_nsmul]; exact ENNReal.ofReal_le_ofReal (by grw [nsmul_eq_mul, card]; exact mod_cast ltδ.le))
  replace good a (m : a ∈ T) : dist (val w (V i (c a * primeClass 𝔭) 1)) (val w (V i (c a) 1)) ≤ η :=
    le_of_not_ge fun l => good (Set.mem_biUnion m ⟨sel, by simpa using l⟩)
  have mu : u ∈ B.group := (frob 𝔭 sel u per (deg ▸ pos)).elim fun _ r => ⟨_, r.2, rfl⟩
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

theorem exists_legs {𝔭 : ℕ → Place F} (a : IsLimit div 𝒰 (fun m => primeClass (𝔭 m)) R N V A) (law : B.IsTrue N div) (prime : ∀ m, (pnorm (𝔭 m)).Prime)
    (far : Tendsto 𝔭 𝒰 cofinite) (fl : Flows N B.group fun p : ι × Cl F => V p.1 p.2) (b : ∀ i, IsBox div (V i))
    (on : ∀ i c, On R (V i c 1)) (I : Finset ι) (e : 0 < ε) : ∃ K, N.field K ∧ rk K < 1 ∧ On Rᶜ K ∧ ∀ i ∈ I, ∃ S, N.field S ∧
      ∀ᶠ c in fine F, ∀ z, (z, c) ∈ B.rel → dist (S ⊔ N.act z K) (V i c 1 ⊔ N.act z K) ≤ ε * (1 - rk K) := by
  have h := law.factors
  obtain ⟨δ, p, one, lt⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ ≤ ε / 7 := ⟨min 1 (ε / 7), by positivity, by simp⟩
  obtain ⟨K, k, o, s, lim⟩ := a.kernels I (δ ^ 2 / 2) (by positivity)
  have μ := sub_pos.2 k.rk_lt
  refine ⟨K, k.mem, k.rk_lt, o, fun i m => ?_⟩
  obtain ⟨n, big⟩ := exists_lt_nsmul (show 0 < δ ^ 2 * (1 - rk K) by positivity) 1
  obtain ⟨C, mC, low⟩ := exists_low law fl (b i) (on i) (n + 1) (ε := δ ^ 2 / 2) (by positivity)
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
  replace r : (z, c) ∈ (a.family h).rel := ⟨B.pos_eq r, fun i => law.theta (a.code i) (a.mem i) r⟩
  refine (d ⟨(z, c), r, mc⟩ (l.trans_eq r.1.symm) (on i c) ?_).trans (by nlinarith)
  have := ge_of_tendsto ((a.tendsto_rk i c).add_const _) ((low {⟨(z, c), r, mc⟩} (by simp)).mono fun _ k => k.1 _ (Finset.mem_singleton_self _))
  have e : rk (A i c) = rk (A i 1) := (a.family h).rk_eq i c
  dsimp only at this ⊢
  nlinarith

instance : Squares where
  out {F _ _ L _ _ _ _} Θ div ι _ V 𝒱 π free high b := by
    by_cases h : Factors Θ.primes div
    swap; · exact .of_forall fun _ _ law => (h law.factors).elim
    obtain ⟨𝔭, prime, far⟩ := exists_primes F
    replace far := far.mono_left (Ultrafilter.of_le _)
    obtain ⟨R, cR, on, lim⟩ := exists_isLimit b h (Ultrafilter.of_le _) far
    have large : Tendsto 𝔭 (Ultrafilter.of (atTop : Filter ℕ)) (Filter.comap (fun 𝔭 => Ideles.pos (primeClass 𝔭)) atTop) :=
      tendsto_comap_iff.2 ((tendsto_comap (f := Ideles.pos)).comp far)
    replace large := large.mono_right ((Filter.comap_mono atTop_le_cofinite).trans (comap_cofinite_le _))
    filter_upwards [lim] with ⟨Z, N⟩ ⟨A, a⟩ B law fl I T cT ε e
    obtain ⟨K, k, lt, ⟨U, sub, cU, oU⟩, ex⟩ := exists_legs a law prime large fl b (fun i c => on i c 1 one_pos) I e
    have ex i : ∃ S, N.field S ∧ (i ∈ I → ∀ᶠ c in fine F, ∀ z, (z, c) ∈ B.rel → dist (S ⊔ N.act z K) (V i c 1 ⊔ N.act z K) ≤ ε * (1 - rk K)) :=
      (em (i ∈ I)).elim (fun m => (ex i m).imp fun _ s => ⟨s.1, fun _ => s.2⟩) fun m => ⟨⊤, Class.top _, (absurd · m)⟩
    choose S mem near using ex
    obtain ⟨g, fix, d⟩ := exists_perm_disjoint cR cU (cT.mono Set.sdiff_subset) (Set.disjoint_sdiff_left (t := T))
    refine ⟨fun i => perm g (S i), perm g K, by simpa using mem, by simpa using k, fun e => lt.ne (by simpa using congrArg rk e),
      On.mono (On.image ⟨U, le_rfl, cU, oU⟩ g) ?_,
      fun c => (((tendsto_mul_fine c).comp (high.mono_left free)).eventually (I.eventually_all.2 near)).mono fun n near z r i m => ?_⟩
    · rintro _ ⟨s, m, rfl⟩ t
      exact d.notMem_of_mem_left ⟨t, fun r => sub m (g.injective (fix _ r) ▸ r)⟩ ⟨s, m, rfl⟩
    · obtain ⟨W, sub, -, e⟩ := on i (c * π n) 1 one_pos
      beta_reduce
      rw [← e g fun s m => fix s (sub m), PartialFieldEmb.map_perm _ _ k, ← Hom.map_sup, ← Hom.map_sup, Emb.dist_eq, Emb.rk_eq]
      exact near i m z r

end SteinbergRankThree.Line.Square
