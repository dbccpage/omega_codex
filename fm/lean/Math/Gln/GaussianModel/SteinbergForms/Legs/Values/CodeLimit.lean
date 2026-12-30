import Gln.GaussianModel.SteinbergForms.Legs.Values.CoverOfCodes
import Gln.GaussianModel.SteinbergForms.Legs.ReciprocityLaw.LimitsAtCMPoints
import Gln.GaussianModel.SteinbergForms.Theta.SolutionCounts

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology Lin.Sub
open GaussianFoundations.Ideles (Place pnorm primeClass toFlow)
open Maass.Legs (Cl fine Factors)
open Maass.Legs.Square

variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {div : Place K → L.Div}

variable (div) in
structure IsBox (V : Cl K → ℝ → L.Sub Unit) : Prop where
  near : ∀ ε > 0, ∃ U ∈ 𝓝 (1 : Cl K), ∀ᶠ c in fine K, ∀ u ∈ U, ∀ t, dist (V (c * u) t) (V c t) ≤ ε
  cheap : ∀ ε > 0, ∃ C, ∀ᶠ c in fine K, ∀ t, ∃ X, Bdl X ∧ dist X (V c t) ≤ ε ∧ ht X ≤ C * Real.exp (t + Ideles.pos c)
  congruent : ∀ ε > 0, ∃ h > 0, ∃ S ∈ cofinite, ∀ᶠ c in fine K, ∀ t, ∀ 𝔭 ∈ S, (pnorm 𝔭).Prime →
    distAt ((h * Real.exp (t + Ideles.pos c) * Real.log (pnorm 𝔭)) • div 𝔭) (V (c * primeClass 𝔭) t) (V c t) ≤ ε

theorem uniformContinuous_of_near {A : Cl K → L.Sub Unit} (h : ∀ ε > 0, ∀ᶠ u in 𝓝 1, ∀ c, dist (A (c * u)) (A c) ≤ ε) :
    UniformContinuous fun z => A ((toFlow K).symm z) := Metric.uniformContinuous_iff_le.2 fun ε e =>
  (Metric.nhds_basis_closedBall.eventually_iff.1 (((map_continuous (toFlow K).symm).tendsto' 1 1 (map_one _)).eventually (h ε e))).imp fun _ =>
    .imp_right fun k a b l => by simpa using @k (b⁻¹ * a) (by rwa [Metric.mem_closedBall, ← dist_mul_left b, mul_inv_cancel_left, mul_one]) ((toFlow K).symm b)

theorem IsClassCode.copy {L' : Lin} [World L'] {φ : Ext L L'} {A} (h : Factors Θ.primes div) (a : IsClassCode (fun 𝔭 => φ.div (div 𝔭)) A) :
    ∀ᶠ k : Copy L' L in φ.copies, IsClassCode div fun c => k (A c) := by
  have := Maass.Legs.countable_place (F := K)
  obtain ⟨s, dense⟩ := TopologicalSpace.exists_dense_seq (Cl K)
  choose C X b d low using fun n : ℕ => a.cheap _ (Nat.one_div_pos_of_nat (n := n))
  filter_upwards [φ.eventually_forall_dom a.continuous, eventually_countable_forall.2 fun n : ℕ × ℕ => φ.eventually_dom (X n.1 (s n.2)),
    eventually_countable_forall.2 fun q : ℚ × Place K => eventually_distAt φ ((q.1 : ℝ) • div q.2)] with k dA dX same
  refine ⟨by simpa [Metric.uniformContinuous_iff, dA] using a.uniformContinuous, fun ε e => ?_, fun ε e => ?_⟩
  · obtain ⟨n, lt⟩ := exists_nat_one_div_lt (half_pos e)
    refine ⟨|C n| * 2, fun c => ?_⟩
    obtain ⟨j, near, pos⟩ := dense.mem_nhds ((Metric.tendsto_nhds.1 (a.continuous.tendsto c) _ (half_pos e)).and
      ((Ideles.continuous_pos.rexp.tendsto c).eventually_le_const (lt_two_mul_self (Real.exp_pos _))))
    have x := dX (n, j)
    refine ⟨_, (k.ht_le x (b ..)).1, ?_, (k.ht_le x (b ..)).2.trans ((low ..).trans ?_)⟩
    · rw [k.emb.dist_eq x (dA c)]; linarith [dist_triangle (X n (s j)) (A (s j)) (A c), d n (s j)]
    · rw [mul_assoc]; exact mul_le_mul (le_abs_self _) pos (by positivity) (by positivity)
  · obtain ⟨t, p, c⟩ := a.congruent ε e
    refine ⟨_, half_pos p, c.mono fun 𝔭 l one c => le_trans ?_ (l one c)⟩
    have log : 0 < Real.log (pnorm 𝔭) := Real.log_pos (mod_cast one.one_lt)
    obtain ⟨q, lo, hi⟩ := exists_rat_btwn (show t / 2 * Real.exp (Ideles.pos c) * Real.log (pnorm 𝔭) < t * Real.exp (Ideles.pos c) * Real.log (pnorm 𝔭) by
      gcongr; exact half_lt_self p)
    refine (GaussianFoundations.distAt_smul_mono _ _ (h.nonneg 𝔭) (by positivity) lo.le).trans ?_
    rw [same (q, 𝔭) _ _ (dA _) (dA _), map_smul]
    exact GaussianFoundations.distAt_smul_mono _ _ (φ.div_nonneg (h.nonneg 𝔭)) (lt_trans (by positivity) lo) hi.le

variable [HasCopies L]

theorem IsBox.exists_code {V} (b : IsBox div V) (h : Factors Θ.primes div) {𝒰 : Ultrafilter ℕ} (free : (𝒰 : Filter ℕ) ≤ atTop) {π : ℕ → Cl K}
    (far : Tendsto π 𝒰 (fine K)) {Y : ℕ → Z → L.Sub Unit} (y : ∀ n, Continuous (Y n)) : ∃ A, IsClassCode div A ∧
      (∀ c, Tendsto (fun m => rk (V (c * π m) (-Ideles.pos (π m)))) 𝒰 (𝓝 (rk (A c)))) ∧ ∀ n g {α : Type} (T : Finset α) (c : α → Cl K) (z : α → Z),
        Tendsto (fun m => rk (T.inf fun a => V (c a * π m) (-Ideles.pos (π m)) ⊔ perm g (Y n (z a)))) 𝒰 (𝓝 (rk (T.inf fun a => A (c a) ⊔ perm g (Y n (z a))))) := by
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out 𝒰 (fun _ => L) (fun _ => 1) free fun _ => one_pos
  obtain ⟨φ, keeps, term, diag⟩ := Λ.toEquivariantLimit.exists_ext
  have : φ.copies.NeBot := φ.neBot_copies keeps (Λ.toEquivariantLimit.hasSwaps_neutral fun _ => HasCopies.swaps)
  have far c := (tendsto_mul_fine c).comp far
  have eq (c d : Cl K) : -Ideles.pos d + Ideles.pos (c * d) = Ideles.pos c := by simp
  have low ε (e : 0 < ε) : ∃ C, ∀ c, ∀ᶠ m in 𝒰, ∃ X, Bdl X ∧ dist X (V (c * π m) (-Ideles.pos (π m))) ≤ ε ∧ ht X / 1 ≤ C * Real.exp (Ideles.pos c) :=
    (b.cheap ε e).imp fun C k c => ((far c).eventually k).mono fun m k => by simpa only [Function.comp_apply, eq, div_one] using k (-Ideles.pos (π m))
  choose A lim using fun c => Λ.exists_lim (X := fun m => V (c * π m) (-Ideles.pos (π m))) fun ε e => (low ε e).elim fun _ k => ⟨_, k c⟩
  have code : IsClassCode (fun 𝔭 => φ.div (div 𝔭)) A := by
    refine ⟨uniformContinuous_of_near fun ε e => (b.near ε e).elim fun O k => mem_of_superset k.1 fun u m c => ?_,
      fun ε e => (low ε e).imp fun C k c => ?_, fun ε e => ?_⟩
    · refine le_of_tendsto ((lim _).tendsto_dist (lim _)) (((far c).eventually k.2).mono fun n k => ?_)
      rw [mul_right_comm]; exact k u m _
    · obtain ⟨X, x⟩ := (k c).choice
      have l := x.mono fun _ x => And.intro x.1 x.2.2
      obtain ⟨Y, y⟩ := Λ.exists_lim (.of_ht_le l)
      exact ⟨Y, (y.ht_le l).1, le_of_tendsto (y.tendsto_dist (lim c)) (x.mono fun _ x => x.2.1), (y.ht_le l).2⟩
    · obtain ⟨t, p, S, s, k⟩ := b.congruent ε e
      refine ⟨t, p, mem_of_superset s fun 𝔭 m one c => le_of_tendsto ((lim _).tendsto_distAt (lim _) ?_) (((far c).eventually k).mono fun n k => ?_)⟩
      · have log : 0 < Real.log (pnorm 𝔭) := Real.log_pos (mod_cast one.one_lt)
        have : 0 < Module.finrank ℚ K := Module.finrank_pos
        rw [map_smul, φ.divisorDegree_div, h.divisorDegree_div, smul_eq_mul]; positivity
      · rw [map_smul, term, mul_right_comm c, ← eq c (π n)]; exact k _ 𝔭 m one
  obtain ⟨k, a, dA, hY⟩ := ((code.copy h).and ((φ.eventually_forall_dom code.continuous).and
    (eventually_countable_forall.2 fun n => (φ.eventually_forall_dom (φ.continuous.comp (y n))).and (φ.eventually_forall_fix (y n))))).exists
  refine ⟨_, a, fun c => by simpa [dA] using (lim c).tendsto_rk, fun n g α T c z => ?_⟩
  convert (Limit.To.finsetInf (s := T) fun a _ => (lim (c a)).sup (diag (perm g (Y n (z a))))).tendsto_rk using 2
  have dY z : k.dom (φ (perm g (Y n z))) := by rw [φ.map_perm]; exact (Absolute.copyEmb k).equalizer (Absolute.copyEmb k) |>.perm_mem g (PartialFieldEmb.equalizer_apply.2 ⟨⟨(hY n).1 z, (hY n).1 z⟩, rfl⟩) |>.1.1
  have fix z : k (φ (perm g (Y n z))) = perm g (Y n z) := by rw [φ.map_perm]; exact ((Absolute.copyEmb k).map_perm g ((hY n).1 z)).trans (congrArg _ ((hY n).2 z))
  have d a (_ : a ∈ T) := Class.sup _ (dA (c a)) (dY (z a))
  simp only [← k.emb.rk_eq (Class.finsetInf _ d), k.emb.map_finsetInf d, k.emb.map_sup (dA ..) (dY _), fix]

omit [HasCopies L] in
theorem hasSections_perm {K X : L.Sub Unit} {ε} (h : HasSections K ε X) (g) : HasSections (perm g K) ε (perm g X) :=
  let ⟨S, n, a, b⟩ := h
  ⟨perm g S, (constants L).perm_mem g n, by simpa using a, by rwa [← Lax.map_pow, ← Hom.map_sup, Emb.excess_hom_eq, Emb.rk_eq]⟩

theorem exists_seq_kernels [Sheaves L] [Places L] (N : Cover Θ Z) : ∃ K : ℕ → L.Sub Unit, (∀ n, N.field (K n)) ∧ ∀ X : L.Sub Unit, N.field X →
    ∀ R : Set Site, R.Countable → ∀ ε > 0, ∃ n g, IsKernel N ε (perm g (K n)) ∧ On Rᶜ (perm g (K n)) ∧ HasSections (perm g (K n)) ε X := by
  classical
  obtain ⟨A, a, ⟨_, low⟩, -, gen⟩ := N.exists_generator
  obtain ⟨s, dense⟩ := TopologicalSpace.exists_dense_seq Z
  obtain ⟨S, cS, on⟩ := HasLim.exists_on fun j => N.act (s j) A
  choose K k off sec using fun n : ℕ => exists_kernel N ((Finset.range n).image fun j => N.act (s j) A) cS (Nat.one_div_pos_of_nat (n := n))
  choose U sub cU fix using off
  let c n : Theta.Config L Unit := ⟨U n, cU n, fun _ => K n, fun _ => ⟨_, le_rfl, cU n, fix n⟩⟩
  choose g d using fun a : ℕ × Finset {R : Set Site // R.Countable} => (c a.1).exists_disjoint (a.2.countable_toSet.biUnion fun R _ => R.2)
  have fresh {R : Set Site} (r : R.Countable) : ∀ᶠ a in atTop, Disjoint (g a '' U a.1) R :=
    (eventually_ge_atTop (0, {⟨R, r⟩})).mono fun a l => (d a).mono_right fun s m => Set.mem_biUnion (x := ⟨R, r⟩) (l.2 (by simp)) m
  have large : Tendsto (Prod.fst : ℕ × Finset {R : Set Site // R.Countable} → ℕ) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have small {ε : ℝ} (e : 0 < ε) := large.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e)
  have ker {ε} (e : 0 < ε) : ∀ᶠ a in atTop, IsKernel N ε (perm (g a) (K a.1)) := (small e).mono fun a l =>
    have ⟨m, lt, n, z, x, y⟩ := (k a.1).mono l
    ⟨N.field.perm_mem _ m, by simpa, n, z, by simpa, by simp only [PartialFieldEmb.map_perm _ _ m]; rwa [← Hom.map_finsetInf, Emb.rk_eq]⟩
  have off {R : Set Site} (r : R.Countable) : ∀ᶠ a in atTop, On Rᶜ (perm (g a) (K a.1)) :=
    (fresh r).mono fun a d => On.mono (((c a.1).move (g a)).on ()) d.subset_compl_right
  have J : Jets (atTop.map fun a => perm (g a) (K a.1)) := by
    refine ⟨eventually_map.2 ((ker one_pos).mono fun _ k => k.2), fun r => off r, fun κ _ ε e => ?_⟩
    obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (Nat.card κ)
    refine eventually_map.2 ((ker p).mono fun K k S n => le_trans ?_ (k.fills (.id L) (S := S) (l := ⊤) fun z => tendsto_const_nhds.congr fun u => ?_))
    · nlinarith [k.2]
    · exact ((N.act (z * u)).exc_apply_apply (N.act.constants_le n) (Class.pow _ k.mem)).symm.trans (by rw [N.act.const _ n, PHom.map_pow _ k.mem]; rfl)
  have : N.field.toClass ≤ J.cls := by
    rw [← gen, fieldOf_toClass]
    refine J.closed.span_le.2 ⟨J.neutral_le, fun ⟨q, z⟩ => dense.induction_on (p := fun z => J.cls (perm q (N.act z A))) z
      ((J.closed _).preimage ((perm q).continuous.comp (N.act.continuous a))) fun j ε e => eventually_map.2 ?_⟩
    filter_upwards [small e, large.eventually (eventually_gt_atTop j), fresh (cS.image q)] with b l gt d
    obtain ⟨h, x, y⟩ := Theta.Config.exists_conj (c := c b.1) (g := q⁻¹ * g b) (Y := fun _ : Unit => N.act (s j) A)
      (fun _ => On.mono (on j) (Set.subset_compl_comm.1 (sub _))) fun _ => On.mono (on j) fun s m ⟨u, i, e⟩ =>
        d.notMem_of_mem_left ⟨u, i, rfl⟩ ⟨s, m, by simp [← e]⟩
    have := hasSections_perm (hasSections_perm ((sec b.1 _ (by simpa using ⟨j, gt, rfl⟩) (N.act.mem (s j) a) (low _).1).mono (k _).2 l) h) q
    rwa [y (), show perm h (K b.1) = perm (q⁻¹ * g b) (K b.1) from congr(($x).ker ()), ← perm_mul, mul_inv_cancel_left] at this
  exact ⟨K, fun n => (k n).mem, fun X x R r ε e => ((ker e).and ((off r).and (eventually_map.1 (this x ε e)))).exists.elim fun a h => ⟨_, _, h⟩⟩

end SteinbergForms.Legs
