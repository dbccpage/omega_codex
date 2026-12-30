import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.ResidueModulus

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations Maass Planes Filter Polynomial Topology RankTwoForms.Integers.Orbits
open GaussianFoundations.Motives (Qbar)
open Angle (Jordan tile node jordan_tile jordan_univ volume_tile)
open MeasureTheory (volume)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] {a a' b α α' : F.I → Qbar} {s s' : Set Angle} {ε ε' : ℝ}
  {J J' : F.I → Finset FldInt}

theorem Solves.eventually (h : F.Solves a α) : ∀ᶠ i in F.𝒰, ∀ j, ∃ y ∈ F.integersAtPrime i, (a i + intEmb j) ^ (F.q i : ℕ) - (a i + intEmb j) = α i + (F.q i : ℕ) * y := by
  by_contra n
  obtain ⟨j, n⟩ := ((F.𝒰.eventually_not.2 n).mono fun _ => not_forall.1).choice
  obtain ⟨r, m, e⟩ := (h.add (.fld j)).exists_eq
  obtain ⟨i, n, m⟩ := (n.and (F.mem_integers_iff_eventually_integersAtPrime.1 m)).exists
  exact n ⟨_, m, by simpa using e i⟩

variable (F) in
abbrev angle (n : F.I → FldInt) (i : F.I) : Qbar := intEmb (n i)

theorem angle_mem (n) : F.angle n ∈ F.integralSequences := F.intEmb_mem _

variable (F) in
def HasAngle (n : F.I → FldInt) (φ : Angle) : Prop := Tendsto (fun i => (F.p i).angle ((F.p i).residue (n i))) F.𝒰 (𝓝 φ)

variable (F) in
theorem exists_hasAngle (φ) : ∃ n, F.HasAngle n φ := (F.exists_tendsto_angle φ.lift).imp fun _ t => by
  simpa only [HasAngle, RayPrime.angle_residue, Angle.coe_lift] using! (Angle.continuous_coe.tendsto _).comp t

variable (F) in
structure IsArc (J : F.I → Finset FldInt) (s : Set Angle) : Prop where
  jordan : Jordan s
  apart : F.PairwiseIncongruent J
  image (i) : (J i).image (F.p i).residue = (F.p i).residues s

theorem isArc (θ) (l : Jordan s) : F.IsArc (F.arc θ s) s :=
  ⟨l, fun _ _ h _ => RayPrime.not_dvd_of_mem_arc h, fun i => by simp [arc, RayPrime.arc, Finset.ext_iff]⟩

theorem IsArc.card (h : F.IsArc J s) (i) : (J i).card = ((F.p i).residues s).card :=
  h.image i ▸ (Finset.card_image_of_injOn fun _ a _ b e => by_contra fun n => h.apart i a b n (RayPrime.dvd_sub_iff.2 e)).symm

theorem IsArc.density (h : F.IsArc J s) : F.Density J (volume.real s) := (F.density_arc 0 h.jordan).congr fun i => by rw [h.card, RayPrime.card_arc]

theorem IsArc.exists_dvd (h : F.IsArc J s) {i k} (m : (F.p i).angle ((F.p i).residue k) ∈ s) : ∃ j ∈ J i, (F.p i).gen ∣ k - j := by
  simpa only [← RayPrime.mem_residues, ← h.image, Finset.mem_image, RayPrime.dvd_sub_iff, eq_comm] using m

theorem IsArc.mem (h : F.IsArc J s) {i j} (m : j ∈ J i) : (F.p i).angle ((F.p i).residue j) ∈ s :=
  (F.p i).mem_residues.1 (h.image i ▸ Finset.mem_image_of_mem _ m)

theorem IsArc.add (h : F.IsArc J .univ) (n : F.I → FldInt) : F.IsArc (fun i => (J i).map (addRightEmbedding (n i))) .univ :=
  ⟨jordan_univ, fun i => by rw [Finset.coe_map]; exact .image ((h.apart i).mono' fun _ _ => by simp [Function.onFun]), fun i => Finset.ext fun r => by
    simpa [eq_sub_iff_add_eq] using Finset.ext_iff.1 (h.image i) (r - (F.p i).residue (n i))⟩

variable [Countable F.I] (P : F.Polys)

theorem isMonic_arc (h : a ∈ F.integralSequences) (l : Jordan s) (z : 0 ≤ ε) : IsMonic F.Integral F.high (F.modulus a (F.arc 0 s) ε) (ε * volume.real s) :=
  F.isMonic_modulus h (F.density_arc 0 l) z

variable (a s ε) in
abbrev Polys.zeros : AddSubgroup P.high.res.Whole := P.high.res.ideal (F.modulus a (F.arc 0 s) ε)

theorem Polys.closed_zeros (h : a ∈ F.integralSequences) (l : Jordan s) (z : 0 ≤ ε) : P.high.res.Closed (P.zeros a s ε) := Acts.closed_ideal _ (isMonic_arc h l z).poly

theorem Polys.zeros_le (h : a ∈ F.integralSequences) (l : Jordan s) (l' : Jordan s') (x : s' ⊆ s) (z : 0 ≤ ε') (e : ε' ≤ ε) : P.zeros a s ε ≤ P.zeros a s' ε' :=
  Acts.ideal_le_of_dvd _ (isMonic_arc h l' z) (isMonic_arc h l (z.trans e)).poly <| .of_forall fun i =>
    pow_dvd_pow_of_dvd_of_le (Finset.prod_dvd_prod_of_subset _ _ _ (RayPrime.arc_mono x)) (F.low.len_mono e i)

theorem comaximal_of_distinct (h : a ∈ F.integralSequences) (h' : a' ∈ F.integralSequences) (l : Jordan s) (l' : Jordan s') (z : 0 ≤ ε) (z' : 0 ≤ ε')
    (d : ∀ᶠ i in F.𝒰, ∀ j ∈ F.arc 0 s i, ∀ k ∈ F.arc 0 s' i, Distinct (W.Integral (W.primes.div (F.p i))) (a i + intEmb j) (a' i + intEmb k)) :
    Comaximal F.Integral (F.modulus a (F.arc 0 s) ε) (F.modulus a' (F.arc 0 s') ε') := by
  classical
  have b : ∀ᶠ i in F.𝒰, Bezout (W.Integral (W.primes.div (F.p i))) (fun n => F.modulus a (F.arc 0 s) ε (i, n)) fun n => F.modulus a' (F.arc 0 s') ε' (i, n) := by
    filter_upwards [F.mem_integers_iff_eventually_powers_integral.1 h, F.mem_integers_iff_eventually_powers_integral.1 h', d] with i h h' d
    simp only [modulus_eq]; exact .equation (fun j _ => h.add (powers_intEmb _ j)) (fun j _ => h'.add (powers_intEmb _ j)) d
  let g i := if IsCoprime (F.modulus a (F.arc 0 s) ε i) (F.modulus a' (F.arc 0 s') ε' i) then F.modulus a' (F.arc 0 s') ε' i else 1
  have e : ∀ᶠ i in F.𝒰, ∀ n, F.modulus a' (F.arc 0 s') ε' (i, n) = g (i, n) := b.mono fun i ⟨_, _, _, _, e⟩ n => (ite_eq_left_iff.2 fun h => (h ⟨_, _, e n⟩).elim).symm
  have e' : ∀ᶠ i in F.scale.𝒰, F.modulus a' (F.arc 0 s') ε' i = g i := eventually_along.2 (e.mono fun _ => .of_forall)
  obtain ⟨u, v, x, y, k⟩ := bezout_along (isMonic_arc h l z) ((isMonic_arc h' l' z').poly.congr e') ((F.mem_integers_iff_eventually_powers_integral.1 h).mono fun i h => F.isMonic_modulus_at h _ z)
    ((b.and e).mono fun i h => by simpa only [h.2] using h.1) fun i => by dsimp only [g]; split; exacts [‹_›, isCoprime_one_right]
  exact ⟨u, v, x, y, e'.mono fun i e => e ▸ k i⟩

theorem Apart.comaximal (d : F.Apart a a') (h : a ∈ F.integralSequences) (h' : a' ∈ F.integralSequences) (l : Jordan s) (l' : Jordan s') (z : 0 ≤ ε) (z' : 0 ≤ ε') :
    Comaximal F.Integral (F.modulus a (F.arc 0 s) ε) (F.modulus a' (F.arc 0 s') ε') :=
  comaximal_of_distinct h h' l l' z z' (Eventually.mono d fun _ d _ _ _ _ => d ..)

omit [Countable F.I] in
theorem disjoint_arc (x : Disjoint s s') (i) : Disjoint (F.arc 0 s i) (F.arc 0 s' i) :=
  Finset.disjoint_left.2 fun _ m m' => Set.disjoint_left.1 x (RayPrime.angle_mem_of_arc m) (RayPrime.angle_mem_of_arc m')

theorem comaximal_arcs (h : a ∈ F.integralSequences) (l : Jordan s) (l' : Jordan s') (x : Disjoint s s') (z : 0 ≤ ε) (z' : 0 ≤ ε') :
    Comaximal F.Integral (F.modulus a (F.arc 0 s) ε) (F.modulus a (F.arc 0 s') ε') := by
  refine comaximal_of_distinct h h l l' z z' (.of_forall fun i j m k m' => ?_)
  have n : j ≠ k := Finset.disjoint_iff_ne.1 (disjoint_arc x i) j m k m'
  exact ⟨by simpa [intEmb_injective.eq_iff], by simpa using powers_inv_intEmb (W := W) (RayPrime.not_dvd_of_mem_arc m m' n)⟩

theorem Polys.mem_zeros_iff (h : a ∈ F.integralSequences) (l : Jordan s) (l' : Jordan s') (o : Disjoint s s') (z : 0 ≤ ε) {y} :
    y ∈ P.zeros a (s ∪ s') ε ↔ y ∈ P.zeros a s ε ∧ y ∈ P.zeros a s' ε := by
  classical
  have c := comaximal_arcs h l l' o z z
  have := P.high.res.mem_ideal_prod (y := y) (s := .univ) (m := ![F.modulus a (F.arc 0 s) ε, F.modulus a (F.arc 0 s') ε])
    (by simp [Fin.forall_fin_two, (isMonic_arc h l z).poly, (isMonic_arc h l' z).poly]) (by simp [Set.Pairwise, Fin.forall_fin_two, c, c.symm])
  have e i : F.modulus a (F.arc 0 s) ε i * F.modulus a (F.arc 0 s') ε i = F.modulus a (F.arc 0 (s ∪ s')) ε i := by
    simp only [modulus, equation]
    rw [← mul_pow, ← Finset.prod_union (disjoint_arc o _)]; congr 2; ext; simp [RayPrime.mem_arc, or_and_right, exists_or]
  simpa [Fin.forall_fin_two, e] using this

variable (F a b) in
def subst (i : F.scale) (p : Qbar[X]) : Qbar[X] := p.comp (C (a i.1) * X + C (b i.1))

theorem degree_subst (i p) : (F.subst a b i p).degree ≤ p.degree := Acts.degree_affine_le ..

theorem isOper_subst (h : a ∈ F.integralSequences) (k : b ∈ F.integralSequences) : IsOper F.Integral (F.subst a b) :=
  isOper_along_of_le (fun _ => ⟨by simp [subst], by simp [subst]⟩) 
    (((F.mem_integers_iff_eventually_powers_integral.1 h).and (F.mem_integers_iff_eventually_powers_integral.1 k)).mono fun i h => by unfold subst; exact IsOper.affine (a := a i) (c := b i) h.1 h.2) degree_subst

theorem modulus_eq_pow (J) : F.modulus a J ε = F.pow (F.equation a J) ε := rfl

theorem Polys.subst_mem_ideal (h : a ∈ F.integralSequences) (h' : a' ∈ F.integralSequences) (k : FldInt) (n : F.I → FldInt) (e : ∀ i, a' i - intEmb k * a i = b i) (o : F.IsArc J s) {t}
    (d : F.Density J' t) (m : ∀ i, ∀ j ∈ J i, ∃ r ∈ J' i, (F.p i).gen ∣ k * j + n i - r) (z : 0 ≤ ε) {y} (w : y ∈ P.high.res.ideal (F.modulus a' J' ε)) :
    P.high.res.run (F.subst (fun _ => intEmb k) (b + F.angle n)) y ∈ P.high.res.ideal (F.modulus a J ε) := by
  have hk := F.const_mem (intEmb k)
  have hb : b + F.angle n ∈ F.integralSequences := add_mem (by rw [← show a' - (fun _ => intEmb k) * a = b from funext e]; exact sub_mem h' (mul_mem hk h)) (angle_mem n)
  have g := comp_mem_bases (equation_mem h' d) hk hb
  have v := divides_of_eval h o.apart g <| .of_forall fun i j x => by
    obtain ⟨_, x, v⟩ := m i j x
    obtain ⟨r, v⟩ := v.trans (Finset.dvd_prod_of_mem (k * j + n i - ·) x)
    refine ⟨_, mul_mem (F.mem_integersAtPrime.2 (powers_gen_div (F.p i)).1) (F.intEmb_memAt i r), ?_⟩
    rw [← mul_assoc, ← coe_q, mul_div_cancel₀ _ (by simp), ← map_mul, ← v, eval_comp, equation, eval_prod, map_prod]
    exact Finset.prod_congr rfl fun r _ => by simp [← e, angle]; ring
  have q ε := F.isMonic_modulus (ε := ε) h' d
  simp only [modulus_eq_pow] at w q
  exact v.run_mem P h o.density g (isOper_subst hk hb) degree_subst q (fun _ _ _ => by simp only [subst, mul_comp, pow_comp]) z w

theorem Polys.subst_mem (h : a ∈ F.integralSequences) (h' : a' ∈ F.integralSequences) (k : FldInt) {n φ} (t : F.HasAngle n φ) (e : ∀ i, a' i - intEmb k * a i = b i) (l : Jordan s) (l' : Jordan s')
    (m : s.MapsTo (k • · + φ) s') (z : 0 ≤ ε) {y} (w : y ∈ P.zeros a' s' ε) : P.high.res.run (F.subst (fun _ => intEmb k) (b + F.angle n)) y ∈ P.zeros a s ε := by
  let T i := Metric.cthickening (dist ((F.p i).angle ((F.p i).residue (n i))) φ) s'
  have d : F.Density (fun i => (F.p i).arc 0 (T i)) (volume.real s') := by
    simpa only [Density, RayPrime.card_arc] using! RayPrime.tendsto_residues_near (T := T) F.tendsto_primes l' (fun _ => Metric.self_subset_cthickening _) fun _ p =>
      (Metric.tendsto_nhds.1 t _ p).mono fun _ h => Metric.cthickening_mono h.le _
  refine P.subst_mem_ideal h h' k n e (isArc 0 l) d (fun i j x => ⟨_, RayPrime.mem_arc.2 ⟨(F.p i).residue (k * j + n i), ?_, rfl⟩, by simp [RayPrime.dvd_sub_iff]⟩) z ?_
  · exact Metric.mem_cthickening_of_dist_le _ _ _ _ (m (RayPrime.angle_mem_of_arc x)) (by simp [RayPrime.smul_angle])
  have q := F.isMonic_modulus h' d z
  obtain ⟨n, ⟨x, rfl⟩, c⟩ := ((P.high.res.exists_emb y).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (ε * volume.real s'))).exists
  rw [← Nat.card_fin n] at c
  have := P.high.res.excess_ker_rem (isMonic_arc h' l' z) q
    (fun i => pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _ (RayPrime.arc_mono (Metric.self_subset_cthickening _))) _) c c
  rw [sub_self, excess_eq_zero₂] at this
  exact (Acts.emb_mem_ideal _ q).2 (this ((Acts.emb_mem_ideal _ (isMonic_arc h' l' z)).1 w))

theorem Polys.rotate_mem (h : a ∈ F.integralSequences) {n φ} (t : F.HasAngle n φ) (l : Jordan s) (l' : Jordan s') (m : s.MapsTo (· + φ) s') (z : 0 ≤ ε) {y} (w : y ∈ P.zeros a s' ε) :
    P.high.res.run (F.subst 1 (F.angle n)) y ∈ P.zeros a s ε := by
  simpa only [zero_add, map_one] using! P.subst_mem (b := 0) h h 1 t (by simp) l l' (by simpa using m) z w

theorem Polys.ideal_eq_zeros (h : a ∈ F.integralSequences) (o : F.IsArc J s) (z : 0 ≤ ε) : P.high.res.ideal (F.modulus a J ε) = P.zeros a s ε := by
  have k {J J'} (o : F.IsArc J s) (o' : F.IsArc J' s) : P.high.res.ideal (F.modulus a J' ε) ≤ P.high.res.ideal (F.modulus a J ε) := fun y w => by
    have := P.subst_mem_ideal (b := 0) h h 1 0 (by simp) o o'.density (fun i j m => by simpa using o'.exists_dvd (o.mem m)) z w
    rwa [show F.subst (fun _ => intEmb 1) (0 + F.angle 0) = fun _ p => p by ext1; ext1; simp [subst, angle], Acts.run_id] at this
  exact (k (isArc 0 o.jordan) o).antisymm (k o (isArc 0 o.jordan))

end RankTwoForms.Points.Far
