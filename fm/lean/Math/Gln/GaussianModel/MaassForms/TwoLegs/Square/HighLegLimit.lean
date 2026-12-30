import Gln.GaussianModel.MaassForms.TwoLegs.Square.ThetaCodes
import Gln.GaussianModel.MaassForms.TwoLegs.Square.Kernels
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place pnorm primeClass)

variable {F : Type} [Field F] [NumberField F] {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Z : Flow} {div : Place F → L.Div} {ι : Type}
  {𝒰 : Ultrafilter ℕ} {π : ℕ → Cl F} {R : Set Site}

theorem factors_map {D : PrimeDivisors L Nat.Primes} (h : Factors D div) (φ : Ext L L') : Factors (φ.weak.primes D) fun 𝔭 => φ.div (div 𝔭) := by
  refine ⟨fun _ => φ.div_nonneg (h.nonneg _), fun _ => (φ.divisorDegree_div _).trans (h.divisorDegree_div _), fun ne => by rw [← φ.div_inf, h.div_inf ne, map_zero],
    h.eventually_ddeg_abs_sub_eq_zero.mono fun p e => ?_⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ fun _ => mem_primesAbove.symm, ← e, ← φ.divisorDegree_div]
  simp [abs, φ.div_sup]

theorem IsThetaCode.map {A} (a : IsThetaCode div A) (φ : Ext L L') : IsThetaCode (fun 𝔭 => φ.div (div 𝔭)) fun c => φ (A c) := by
  refine ⟨by simpa using a.near, fun ε e => (a.cheap ε e).imp fun C h c => ?_, by simpa only [← map_smul, φ.distAt_eq] using a.congruent⟩
  obtain ⟨X, b, d, l⟩ := h c
  exact ⟨φ X, φ.bdl_iff.2 b, by simpa using d, by rwa [φ.ht_eq b]⟩

theorem distAt_smul_mono {U : L.Div} (u : 0 ≤ U) (d : 0 < ddeg U) {s t : ℝ} (p : 0 < s) (l : s ≤ t) (X Y : L.Sub Unit) :
    distAt (s • U) X Y ≤ distAt (t • U) X Y := by
  have m : Measurable (order U) := measurable_order U
  refine le_of_mul_le_mul_left ?_ d
  rw [← integral_locDist_mul X Y u p, ← integral_locDist_mul X Y u (p.trans_le l)]
  exact integral_mono (integrable_locDist _ _ (integrable_order _) (m.const_mul _)) (integrable_locDist _ _ (integrable_order _) (m.const_mul _)) fun v =>
    mul_le_mul_of_nonneg_left (monotone_locDist _ _ _ (mul_le_mul_of_nonneg_right l (order_nonneg ..))) (order_nonneg ..)

theorem eventually_distAt (φ : Ext L L') (U : L.Div) :
    ∀ᶠ k : Copy L' L in φ.copies, ∀ X Y : L'.Sub Unit, k.dom X → k.dom Y → distAt U (k X) (k Y) = distAt (φ.div U) X Y := by
  filter_upwards [φ.eventually_vol (ι := (Unit ⊕ Unit) ⊕ Unit) (Sum.elim (fun _ => 0) fun _ => -U)] with k h X Y x y
  simp only [distAt, lenAt, φ.divisorDegree_div, k.emb.rk_eq x, k.emb.rk_eq y]
  rw [← k.emb.map_prod x y, ← k.emb.map_map _ (Class.prod _ x y), h _ (Class.map _ (Class.prod _ x y))]
  congr! 7 with (i | i) <;> simp

theorem IsThetaCode.copy {φ : Ext L L'} {A} (h : Factors Θ.primes div) (a : IsThetaCode (fun 𝔭 => φ.div (div 𝔭)) A) :
    ∀ᶠ k : Copy L' L in φ.copies, IsThetaCode div fun c => k (A c) := by
  have := countable_place (F := F)
  obtain ⟨s, dense⟩ := TopologicalSpace.exists_dense_seq (Cl F)
  choose C X b d low using fun n : ℕ => a.cheap _ (Nat.one_div_pos_of_nat (n := n))
  filter_upwards [φ.eventually_forall_dom a.continuous, eventually_countable_forall.2 fun n : ℕ × ℕ => φ.eventually_dom (X n.1 (s n.2)),
    eventually_countable_forall.2 fun q : ℚ × Place F => eventually_distAt φ ((q.1 : ℝ) • div q.2)] with k dA dX same
  refine ⟨by simpa [dA] using a.near, fun ε e => ?_, fun ε e => ?_⟩
  · obtain ⟨n, lt⟩ := exists_nat_one_div_lt (half_pos e)
    refine ⟨|C n| * 2, fun c => ?_⟩
    obtain ⟨j, near, pos⟩ := dense.mem_nhds ((Metric.tendsto_nhds.1 (a.continuous.tendsto c) _ (half_pos e)).and
      ((Ideles.continuous_pos.rexp.tendsto c).eventually_le_const (lt_two_mul_self (Real.exp_pos _))))
    have x := dX (n, j)
    refine ⟨_, (k.ht_le x (b ..)).1, ?_, (k.ht_le x (b ..)).2.trans ((low ..).trans ?_)⟩
    · rw [k.emb.dist_eq x (dA c)]; linarith [dist_triangle (X n (s j)) (A (s j)) (A c), d n (s j)]
    · rw [mul_assoc]; exact mul_le_mul (le_abs_self _) pos (by positivity) (by positivity)
  · obtain ⟨t, p, c⟩ := a.congruent ε e
    refine ⟨_, half_pos p, c.mono fun 𝔭 l c j => le_trans ?_ (l c j)⟩
    have log : 0 < Real.log (pnorm 𝔭) := Real.log_pos (mod_cast Ideles.one_lt_pnorm 𝔭)
    have deg : 0 < ddeg (div 𝔭) := h.divisorDegree_div 𝔭 ▸ inv_pos.2 (mod_cast Module.finrank_pos)
    obtain ⟨q, lo, hi⟩ := exists_rat_btwn (show t / 2 * Real.exp (Ideles.pos c) * Real.log (pnorm 𝔭) < t * Real.exp (Ideles.pos c) * Real.log (pnorm 𝔭) by
      gcongr; exact half_lt_self p)
    refine (distAt_smul_mono (h.nonneg 𝔭) deg (by positivity) lo.le ..).trans ?_
    rw [same (q, 𝔭) _ _ (dA _) (dA _), map_smul]
    exact distAt_smul_mono (φ.div_nonneg (h.nonneg 𝔭)) (by rwa [φ.divisorDegree_div]) (lt_trans (by positivity) lo) hi.le ..

theorem IsThetaCode.eventually_mem [HasCopies L] [Integers.Large L'] {φ : Ext L L'} {A} (h : Factors Θ.primes div) (k : φ.Keeps)
    (a : IsThetaCode (fun 𝔭 => φ.div (div 𝔭)) A) : ∀ᶠ N in covers Θ, ∀ c, (constants L' ⊔ N.2.field.image φ.toFieldEmbedding) (A c) := by
  obtain ⟨Ω, cl⟩ := exists_isClosure Θ
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := cl.1
  obtain ⟨θ, -, code⟩ := exists_classes (factors_map h φ)
  obtain ⟨M, le⟩ := (eventually_fieldOf_le (Θ := Θ.map φ.weak) (code A a)).exists
  have l := le_closure_of_galois (theorem6 Θ E cl L' φ k.slopes).1 M.2.isGaloisExt
  have : constants L' ⊔ Ω.image φ.toFieldEmbedding ≤ Absolute.eventual (covers Θ) fun N => constants L' ⊔ N.2.field.image φ.toFieldEmbedding :=
    sup_le (fun _ _ _ n => .of_forall fun _ => SubField.sup_left n) fun _ _ _ ⟨X, m, e⟩ => (eventually_mem_covers cl m).mono fun N m =>
      SubField.sup_right (F' := N.2.field.image φ.toFieldEmbedding) ⟨X, m, e⟩
  exact Absolute.eventually_forall_mem a.continuous fun c => this (l (le (fieldOf_self (fun z => A ((Ideles.toFlow F).symm z)) (Ideles.toFlow F c))))

def back (V : Cl F → ℝ → L.Sub Unit) (c d : Cl F) : L.Sub Unit := V (c * d) (Real.exp (-Ideles.pos d))

theorem tendsto_mul_fine (c : Cl F) : Tendsto (c * ·) (fine F) (fine F) :=
  tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_atTop_add_const_left (fine F) (Ideles.pos c) tendsto_comap)

theorem exists_thetaCode {V} (b : IsBox div V) (h : Factors Θ.primes div) (far : Tendsto π 𝒰 (fine F)) (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L')
    (φ : Ext L L') (term : ∀ n U, Λ.term n (φ.div U) = U) : ∃ A, IsThetaCode (fun 𝔭 => φ.div (div 𝔭)) A ∧ ∀ c, Λ.To (fun m => back V c (π m)) (A c) := by
  have far c := (tendsto_mul_fine c).comp far
  have eq (c d : Cl F) : Real.exp (-Ideles.pos d) * Real.exp (Ideles.pos (c * d)) = Real.exp (Ideles.pos c) := by simp [← Real.exp_add]
  have low ε (e : 0 < ε) : ∃ C, ∀ c, ∀ᶠ m in 𝒰, ∃ X, Bdl X ∧ dist X (back V c (π m)) ≤ ε ∧ ht X / 1 ≤ C * Real.exp (Ideles.pos c) :=
    (b.cheap ε e).imp fun C k c => ((far c).eventually k).mono fun m k => by
      simpa only [Function.comp_apply, eq, div_one, back] using k _ (Real.exp_pos (-Ideles.pos (π m)))
  choose A lim using fun c => Λ.exists_lim (X := fun m => back V c (π m)) fun ε e => (low ε e).elim fun _ k => ⟨_, k c⟩
  refine ⟨A, ⟨fun ε e => (b.near ε e).imp fun O k => ⟨k.1, fun c u m => ?_⟩, fun ε e => (low ε e).imp fun C k c => ?_, fun ε e => ?_⟩, lim⟩
  · refine le_of_tendsto ((lim _).tendsto_dist (lim _)) (((far c).eventually k.2).mono fun n k => ?_)
    rw [back, mul_right_comm]; exact k u m _ (Real.exp_pos _)
  · obtain ⟨X, x⟩ := (k c).choice
    have l := x.mono fun _ x => And.intro x.1 x.2.2
    obtain ⟨Y, y⟩ := Λ.exists_lim (.of_ht_le l)
    exact ⟨Y, (y.ht_le l).1, le_of_tendsto (y.tendsto_dist (lim c)) (x.mono fun _ x => x.2.1), (y.ht_le l).2⟩
  · obtain ⟨t, p, S, s, k⟩ := b.congruent ε e
    refine ⟨t, p, mem_of_superset s fun 𝔭 m c j => le_of_tendsto ((lim _).tendsto_distAt (lim _) ?_) (((far c).eventually k).mono fun n k => ?_)⟩
    · have log : 0 < Real.log (pnorm 𝔭) := Real.log_pos (mod_cast Ideles.one_lt_pnorm 𝔭)
      have : 0 < Module.finrank ℚ F := Module.finrank_pos
      rw [map_smul, φ.divisorDegree_div, h.divisorDegree_div, smul_eq_mul]; positivity
    · rw [map_smul, term, back, mul_right_comm c, ← eq c (π n)]; exact k _ (Real.exp_pos _) 𝔭 m j

variable (div 𝒰 π R) in
structure IsLimit (N : Cover Θ Z) (V : ι → Cl F → ℝ → L.Sub Unit) (A : ι → Cl F → L.Sub Unit) : Prop where
  code (i) : IsThetaCode div (A i)
  mem (i c) : N.field (A i c)
  on (i) : On R (A i 1)
  invariant {i u} : (∀ c, ∀ s > 0, V i (c * u) s = V i c s) → ∀ c, A i (c * u) = A i c
  tendsto_rk (i c) : Tendsto (fun m => rk (back (V i) c (π m))) 𝒰 (𝓝 (rk (A i c)))
  kernels (I : Finset ι) : ∀ ε > 0, ∃ K, IsKernel N ε K ∧ On Rᶜ K ∧ (∀ i ∈ I, HasSections K ε (A i 1)) ∧
    ∀ (i) {α : Type} (T : Finset α) (c : α → Cl F) (z : α → Z),
      Tendsto (fun m => rk (T.inf fun a => back (V i) (c a) (π m) ⊔ N.act (z a) K)) 𝒰 (𝓝 (rk (T.inf fun a => A i (c a) ⊔ N.act (z a) K)))

theorem exists_isLimit [HasCopies L] [Countable ι] {V : ι → Cl F → ℝ → L.Sub Unit} (b : ∀ i, IsBox div (V i)) (h : Factors Θ.primes div)
    (free : (𝒰 : Filter ℕ) ≤ atTop) (far : Tendsto π 𝒰 (fine F)) :
    ∃ R : Set Site, R.Countable ∧ (∀ i c, ∀ s > 0, On R (V i c s)) ∧ ∀ᶠ N in covers Θ, ∃ A, IsLimit div 𝒰 π R N.2 V A := by
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out 𝒰 (fun _ => L) (fun _ => 1) free fun _ => one_pos
  obtain ⟨j, kj, term, diag⟩ := Λ.toEquivariantLimit.exists_ext
  obtain ⟨L', _, ψ, kψ, _⟩ := Large.exists_large (j.weak.primes Θ.primes) (Λ.toEquivariantLimit.hasSwaps_neutral fun _ => HasCopies.swaps)
  choose B code lim using fun i => exists_thetaCode (b i) h far Λ j term
  let φ := ψ.comp j
  have : φ.copies.NeBot := φ.neBot_copies (kψ.comp kj) HasCopies.swaps
  replace code i : IsThetaCode (fun 𝔭 => φ.div (div 𝔭)) fun c => ψ (B i c) := (code i).map ψ
  choose S cS oS using fun i => (b i).on
  choose S' cS' oS' using fun i => Sited.exists_fixed (ψ (B i 1))
  have r := Set.countable_iUnion fun i => (cS i).union (cS' i)
  refine ⟨_, r, fun i c s p => On.mono (oS i c s p) (Set.subset_iUnion_of_subset i Set.subset_union_left), ?_⟩
  filter_upwards [eventually_countable_forall.2 fun i => (code i).eventually_mem h (kψ.comp kj)] with ⟨Z, N⟩ mem
  choose K ker off sec using fun n : Finset ι × ℕ => exists_sections N φ n.1 (fun i => mem i 1) r (Nat.one_div_pos_of_nat (n := n.2))
  choose! Γ const big small using sec
  have le : constants L' ⊔ N.field.image φ.toFieldEmbedding ≤ Absolute.eventual φ.copies fun k => into (Absolute.copyEmb k) N.field := by
    refine sup_le (fun _ _ X n => (φ.eventually_dom X).mono fun k d => into_apply.2 ⟨d, N.act.constants_le (k.neutral d n)⟩) ?_
    rintro _ _ _ ⟨X, m, rfl⟩
    exact ((φ.eventually_dom (φ X)).and (φ.eventually_fix X)).mono fun k d => into_apply.2 ⟨d.1, show N.field (k (φ X)) from d.2.symm ▸ m⟩
  have cK n : Continuous fun z => N.act z (K n) := N.act.continuous (ker n).mem
  obtain ⟨k, hA, hK⟩ := ((eventually_countable_forall.2 fun i => ((code i).copy h).and (Absolute.eventually_forall_mem (code i).continuous fun c => le (mem i c))).and
    (eventually_countable_forall.2 fun n => ((φ.eventually_forall_dom (φ.continuous.comp (cK n))).and (φ.eventually_forall_fix (cK n))).and
      (eventually_countable_forall.2 fun i => φ.eventually_dom (Γ n i)))).exists
  have dA i c : k.dom (ψ (B i c)) := (into_apply.1 ((hA i).2 c)).1
  refine ⟨fun i c => k (ψ (B i c)), fun i => (hA i).1, fun i c => (into_apply.1 ((hA i).2 c)).2,
    fun i => (Absolute.copyEmb k).on (dA i 1) ⟨S' i, Set.subset_iUnion_of_subset i Set.subset_union_right, cS' i, oS' i⟩, fun {i u} e c => ?_,
    fun i c => by simpa [dA] using (lim i c).tendsto_rk, fun I ε e => ?_⟩
  · rw [(lim i (c * u)).unique ((lim i c).congr (.of_forall fun m => by rw [back, back, mul_right_comm, e _ _ (Real.exp_pos _)]))]
  obtain ⟨n, lt⟩ := exists_nat_one_div_lt e
  obtain ⟨⟨dK, fix⟩, dΓ⟩ := hK (I, n)
  simp only [Function.comp_apply] at dK
  refine ⟨K (I, n), (ker _).mono lt.le, off _, fun i m => .mono (ker _).2 lt.le ⟨k (Γ (I, n) i), k.neutral (dΓ i) (const _ i m), ?_, ?_⟩, fun i α T c z => ?_⟩
  · rw [k.emb.rk_eq (dA ..), k.emb.rk_eq (dΓ i)]; exact big (I, n) i m
  · specialize dK 1; specialize fix 1
    rw [N.act.one_apply (ker _).mem] at dK fix
    have := small (I, n) i m
    rwa [← k.emb.exc_apply_apply (dΓ i) (Class.sup _ (dA ..) (Class.pow _ dK)), k.emb.map_sup (dA ..) (Class.pow _ dK), k.emb.map_pow dK, fix, Emb.rk_eq] at this
  · convert (Limit.To.finsetInf (s := T) fun a _ => (lim i (c a)).sup (diag (N.act (z a) (K (I, n))))).tendsto_rk using 2
    have d a (_ : a ∈ T) := Class.sup _ (dA i (c a)) (dK (z a))
    refine Eq.trans ?_ ((k.emb.rk_eq (Class.finsetInf _ d)).trans (Eq.trans (by simp [φ]) (ψ.rk_eq _)))
    simp only [k.emb.map_finsetInf d, k.emb.map_sup (dA ..) (dK _), fix]

end Maass.Legs.Square
