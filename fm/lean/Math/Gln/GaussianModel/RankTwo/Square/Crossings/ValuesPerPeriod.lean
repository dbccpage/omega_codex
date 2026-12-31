import Gln.GaussianModel.RankTwo.Square.Crossings.NormalClosureQuotient
import Gln.GaussianModel.RankTwo.Square.Crossings.JointLaw
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Places
import Gln.GaussianModel.MaassForms.Congruence.Isogenies.Covers.GaloisGroupInvariance

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Graphs Lin.Sub Sheaf Filter Topology MeasureTheory Set
open Real (exp log)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Θ : Integers.Theta L} (Q : Square Θ)
  {v : L.Place}

instance : (𝓝 v ⊓ ae volume).NeBot := inf_neBot_iff.2 fun _ n _ a => mem_closure_iff_nhds.1 (Measure.dense_of_ae a v) _ n

private theorem dist_of_equiv {Z} {c : Curve L Z} {v w : c.Periodic} (h : v ≈ w) : ∃ z, ∀ X Y : L.Sub Unit, c.Alg X → c.Alg Y →
    dist (val v.place X) (val v.place Y) = dist (val w.place (c.tr z X)) (val w.place (c.tr z Y)) := by
  obtain ⟨z, h⟩ := h
  have key {X Y : L.Sub Unit} (x : c.Expr X) (y : c.Expr Y) :
      dist (val v.place X) (val v.place Y) = dist (val w.place (c.tr z X)) (val w.place (c.tr z Y)) := by
    obtain ⟨S, s, a, b⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
    obtain ⟨g, d⟩ := Site.exists_disjoint s c.σ.countable
    have := h ⟨Bool, fun i => perm g (cond i X Y), by simp [c.C.expr_perm g x, c.C.expr_perm g y], by
      rintro (_ | _); exacts [On.compl (On.image b g) d, On.compl (On.image a g) d]⟩ 1
    have e {T : Type} [Lattice T] [OrderBot T] [RankLattice T] (a b : T) : dist a b = 2 * rk (a ⊔ b) - rk a - rk b := by
      rw [dist_eq_rk]; linarith [rk_sup_add_inf a b]
    have r (v : L.Place) (a b : (Fib v).Sub Unit) : rk (perm g a ⊔ perm g b) = rk (a ⊔ b) := by rw [← Hom.map_sup, Emb.rk_eq]
    simpa [e, r, Curve.Family.share, Curve.Family.span, val_perm] using this
  refine ⟨z, fun X Y x y => ?_⟩
  obtain ⟨A, a, s⟩ := Class.closure_iff_seq.1 x
  obtain ⟨B, b, t⟩ := Class.closure_iff_seq.1 y
  have k (v : L.Place) := (val v).continuous (ι := Unit) |>.tendsto
  exact tendsto_nhds_unique ((((k _ _).comp s).dist ((k _ _).comp t)).congr fun n => key (a n) (b n))
    (((k _ _).comp (((c.tr z).tendsto_iff (.of_forall fun n => c.alg_of_expr (a n)) x).2 s)).dist
      ((k _ _).comp (((c.tr z).tendsto_iff (.of_forall fun n => c.alg_of_expr (b n)) y).2 t)))

def StandsFor (φ : Ext L L') (V : L'.Div) (J : L.Place → ℝ) : Prop := ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι}, Bdl X →
  ∀ t ≥ (0 : ℝ), lenAt (t • V) f (φ X) = lenMod (t • J) ((sheaf X).map f)

theorem StandsFor.integral_dist {φ : Ext L L'} {V J} (h : StandsFor φ V J) (d : 0 ≤ V) (i : Integrable J) (n : 0 ≤ J) (e : ∫ v, J v = ddeg V)
    {ι : Type} [Finite ι] (X Y : L.Sub ι) : ∫ v, order V v * dist (val v (φ X)) (val v (φ Y)) = ∫ v, J v * dist (val v X) (val v Y) := by
  have key (B : L.Sub (ι ⊕ ι)) : ∫ v, order V v * rk ((val v (φ B)).map (.fst + .snd)) = ∫ v, J v * rk ((val v B).map (.fst + .snd)) := by
    refine isClosed_induction_of_bdl B (isClosed_eq ((continuous_integral_rk _ (integrable_order V)).comp φ.continuous) (continuous_integral_rk _ i)) fun B b => ?_
    simpa [b] using tendsto_nhds_unique_of_eventuallyEq (tendsto_lenAt_div _ d (φ B)) (tendsto_lenMod_div i (.of_forall n) ((sheaf B).map (.fst + .snd)))
      (eventually_mem_nhdsWithin.mono fun t p => congrArg (· / t) (h _ b t (le_of_lt p)))
  rw [integral_dist_val d, ← Lax.map_prod, key, ← e, ← integral_const_mul, ← integral_mul_const,
    ← integral_sub ((integrable_mul_rk _ i _).const_mul 2) (i.mul_const _)]
  congr 1 with v
  have := rk_sup_add_inf (val v X) (val v Y)
  simp only [Lax.map_prod, ← Lin.Sub.sup_eq_map, dist_eq_rk, Spec.rk_eq, Emb.rk_eq] at this ⊢
  linear_combination J v * this

variable [HasCopies L]

theorem exists_larger_curve : ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (φ : Ext L L') (c : Curve L' Q.O.Z) (D : PrimeDivisors L' Nat.Primes),
    c.Arithmetic ∧ (∀ p, StandsFor φ (D.div p) (Q.normal.big.ord p)) ∧
      ∀ {X : L.Sub Unit}, Q.O.N.field X → c.Alg (φ X) ∧ ∀ z, c.tr z (φ X) = φ (Q.O.N.act z X) := by
  classical
  let J p v := if ∀ q ≠ p, Q.normal.big.ord q v = 0 then Q.normal.big.ord p v else 0
  have eq p : Q.normal.big.ord p =ᵐ[volume] J p := by
    filter_upwards [ae_all_iff.2 fun q => ae_all_iff.2 fun n : q ≠ p => Q.normal.big.ord_disjoint n] with v h using by grind
  have j p : Motives.GaloisCurveConstruction.Divisible (J p) := .congr (fun _ l => (Q.normal.big.regular_ord p l).imp fun _ h => h.2) (eq p)
  obtain ⟨L₁, _, φ₁, u, k₁, s, dis, h⟩ := Motives.GaloisCurveConstruction.exists_divisors L
  let D : PrimeDivisors L₁ Nat.Primes := ⟨fun p => u _ (j p), fun p => (h ..).1 fun v => ite_nonneg (Q.normal.big.ord_nonneg p v) le_rfl,
    fun p => (h ..).2.1.trans ((integral_congr_ae (eq p)).symm.trans (Q.normal.big.integral_ord p)), fun {p q} n => dis _ _ _ _ (funext fun v => by
      have := Q.normal.big.ord_nonneg p v; have := Q.normal.big.ord_nonneg q v; simp only [Pi.inf_apply, Pi.zero_apply, J]; grind)⟩
  obtain ⟨L₂, _, φ₂, k₂, _⟩ := GaussianFoundations.Large.exists_large D (s HasCopies.swaps)
  obtain ⟨N, same⟩ := Maass.Congruence.Covers.exists_sameCover Q.O.N (φ₂.comp φ₁) (k₂.comp k₁).slopes
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  let χ := R.ext.comp φ₂; let φ := χ.comp φ₁
  refine ⟨L', _, _, _, φ, R.curve, χ.weak.primes D, Motives.GaloisCurveConstruction.arithmetic R, fun p _ _ _ _ f B b t l => ?_,
    fun m => ⟨R.alg (same.mem m), fun z => (R.tr_ext (same.mem m) z).trans (congrArg (R.ext ·) (same.act z m))⟩⟩
  rw [WeakExt.primes_div, Ext.weak_div, ← map_smul]
  exact (χ.lenAt_eq _ _ (φ₁ B)).trans (((h ..).2.2.2 _ b t l).trans (lenMod_congr ((eq p).const_smul t).symm _))

def HasReference (p : Nat.Primes) : Prop := ∃ (f : L.Sub Unit → L.Sub Unit → ℝ) (θ : Q.O.Z), Q.O.Z.pos θ = log p ∧
  (∀ X, Q.O.N.field X → f (Q.O.N.act θ X) X = 0) ∧ ∀ v, (∀ᶠ w in 𝓝 v ⊓ ae volume, 0 < Q.normal.big.ord p w) →
    ∃ s, ∀ X Y, Q.O.N.field X → Q.O.N.field Y → dist (val v X) (val v Y) = f (Q.O.N.act s X) (Q.O.N.act s Y)

theorem eventually_hasReference : ∀ᶠ p in cofinite, Q.HasReference p := by
  obtain ⟨L', _, _, _, φ, c, D, ar, div, tr⟩ := Q.exists_larger_curve
  have := ar.primeCrossings; have := c.hasZeros Main.riemann; have := GaussianFoundations.Zeros.riemann Main.riemann; have := GaussianFoundations.Crossings.arith ar
  filter_upwards [eventually_unramified c ⟨.id _, Function.surjective_id, fun _ => rfl⟩ Q.O.part.lie] with p un
  have e : order (D.div p) =ᵐ[volume] c.ord p := by
    refine c.ord_eq (order_nonneg _) ((integral_order (D.div_nonneg p)).trans (D.divisorDegree_div p)) fun ε e => ?_
    obtain ⟨w, ψ, α, o, o', -, -, s⟩ := Q.normal.big.exists_steady p e
    have a χ := tr (Q.mem_of_alg_big ((Q.normal.big.factor w).alg_K χ))
    have k {ψ : ℝ → ℝ} (o : Rules.IsOpenProfile (ψ ∘ Q.O.Z.pos)) u :
        c.tr u (φ (Q.normal.big.kernel w fun z => ψ (Q.O.Z.pos z - 0))) = φ (Q.normal.big.kernel w fun z => ψ (Q.O.Z.pos z - Q.O.Z.pos u)) := by
      simp only [sub_zero]
      rw [(a _).2, ← Q.normal.tr_eq u ((Q.normal.big.factor w).alg_K _)]
      exact congrArg (φ ·) (((Q.normal.big.factor w).tr_K o.profile u).trans (congrArg _ (funext fun z => by simp [Flow.shift, sub_eq_add_neg])))
    exact ⟨fun t => φ (Q.normal.big.kernel w fun z => ψ (Q.O.Z.pos z - t)), fun t => φ (Q.normal.big.kernel w fun z => α (Q.O.Z.pos z - t)),
      (a _).1, (a _).1, fun u => ⟨k o u, k o' u⟩,
      Motives.GaloisCurveConstruction.steady_map φ D s (Q.normal.big.ord_nonneg p) (Q.normal.big.integral_ord p) fun _ => div p _⟩
  have periodic : ∀ᵐ v ∂GaussianFoundations.Integers.placesOver D p, ∃ θ, Q.O.Z.pos θ = log p ∧ c.stab v = .zpowers θ := by
    refine (ae_withDensity_iff (measurable_order _).ennreal_ofReal).2 ?_
    obtain ⟨f, -, pos, h⟩ := exists_frob c ⟨.id _, Function.surjective_id, fun _ => rfl⟩ p
    filter_upwards [e, (h un).image_stab] with v e h n using ⟨f v, pos v, SetLike.ext' ((image_id _).symm.trans (h (by simpa [e] using n)))⟩
  obtain ⟨w, θ, pos, o⟩ := periodic.exists
  have per {X : L.Sub Unit} (x : Q.O.N.field X) {z} (m : z ∈ Subgroup.zpowers θ) : val w (φ (Q.O.N.act z X)) = val w (φ X) :=
    (congrArg (val w ·) ((tr x).2 z)).symm.trans (o.ge m _ (tr x).1)
  refine ⟨fun X Y => dist (val w (φ X)) (val w (φ Y)), θ, pos, fun X x => dist_eq_zero.2 (per x (Subgroup.mem_zpowers _)), fun v h => ?_⟩
  let T := {X : L.Sub Unit // Q.O.N.field X}
  let F s (x : T × T) := dist (val w (φ (Q.O.N.act s x.1.1))) (val w (φ (Q.O.N.act s x.2.1)))
  let G (v : L.Place) (x : T × T) := dist (val v x.1.1) (val v x.2.1)
  have cont (x : T) := (val w).continuous.comp (φ.continuous.comp (Q.O.N.act.continuous x.2))
  have compact : IsCompact (range F) := by
    convert (Q.O.Z.isCompact_setOf_pos_mem_Icc 0 (log p)).image (f := F) (continuous_pi fun x => (cont x.1).dist (cont x.2))
    refine (range_subset_iff.2 fun s => ?_).antisymm (image_subset_range ..)
    obtain ⟨n, m, -⟩ := existsUnique_add_zsmul_mem_Ico (log_pos p) (Q.O.Z.pos s) 0
    exact ⟨s * θ ^ n, by simpa [pos] using Ico_subset_Icc_self m, funext fun ⟨x, y⟩ => by
      simp only [F, Q.O.N.act.mul_apply _ _ x.2, Q.O.N.act.mul_apply _ _ y.2, per (Q.O.N.act.mem s x.2) (Subgroup.zpow_mem_zpowers θ n),
        per (Q.O.N.act.mem s y.2) (Subgroup.zpow_mem_zpowers θ n)]⟩
  suffices G v ∈ range F from this.imp fun s e X Y x y => (congrFun e (⟨X, x⟩, ⟨Y, y⟩)).symm
  refine compact.isClosed.closure_subset (mem_closure_iff_nhds.2 fun U n => ?_)
  obtain ⟨I, t, n, sub⟩ := Filter.mem_pi'.1 (nhds_pi (a := G v) ▸ n)
  have closed := (compact.image I.continuous_restrict).isClosed
  suffices I.restrict (G v) ∈ I.restrict '' range F from
    let ⟨g, m, e⟩ := this; ⟨g, sub fun i m => (show g i = G v i from congrFun e ⟨i, m⟩) ▸ mem_of_mem_nhds (n i), m⟩
  have m := (measurable_ord Q.normal.big p).ennreal_ofReal
  have mean (f : L.Place → ℝ) : ∫ v, f v ∂volume.withDensity (fun v => .ofReal (Q.normal.big.ord p v)) = ∫ v, Q.normal.big.ord p v * f v := by
    simp [integral_withDensity_eq_integral_toReal_smul m, ord_nonneg]
  have : IsProbabilityMeasure (volume.withDensity fun v => .ofReal (Q.normal.big.ord p v)) := isProbabilityMeasure_iff_real.2 (by simpa [integral_ord] using mean 1)
  have law := joint_law_of_means (ν := volume.withDensity fun v => .ofReal (Q.normal.big.ord p v)) (ν' := GaussianFoundations.Integers.placesOver D p) φ.weak (fun i : I => i.1.1.1) (·.1.2.1)
    closed.measurableSet.compl fun X Y => by
      rw [mean, GaussianFoundations.Integers.integral_placesOver]
      exact StandsFor.integral_dist (div p) (D.div_nonneg p) (integrable_ord ..) (ord_nonneg _ _) (by rw [integral_ord, D.divisorDegree_div]) X Y
  have ae : ∀ᵐ v ∂volume.withDensity fun v => .ofReal (Q.normal.big.ord p v), I.restrict (G v) ∈ I.restrict '' range F := by
    refine law.symm.trans (ae_iff.1 (periodic.mono fun v ⟨_, k, s⟩ => ?_))
    obtain ⟨z, e⟩ := dist_of_equiv (ar.zeros.orbit ⟨v, _, k ▸ log_pos p, s⟩ ⟨w, _, pos ▸ log_pos p, o⟩ (k.trans pos.symm))
    exact ⟨_, ⟨z, rfl⟩, funext fun ⟨⟨x, y⟩, _⟩ => by simpa [(tr x.2).2, (tr y.2).2] using (e _ _ (tr x.2).1 (tr y.2).1).symm⟩
  refine closed.mem_of_tendsto (b := 𝓝 v ⊓ MeasureTheory.ae volume) (((show Continuous fun v => I.restrict (G v) by fun_prop).tendsto v).mono_left inf_le_left) ?_
  filter_upwards [((ae_withDensity_iff m).1 ae).filter_mono inf_le_right, h] with v k l using k (by simpa)

end RankTwoForms.Square
