import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.GenericOrbits
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.Dilation
import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Orbit
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Statement

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology RankTwoForms.Integers.Orbits RankTwoForms.Integers.Orbits.Galois Cover
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I]

theorem Chart.dilate_jets {P : F.Chart} {A B} (h : P.System A B) {m} (i : Function.Injective (P.dilate (Fin m))) (g) :
    (P.dilate (Fin m)).image (P.chart.jets A m g) = P.jets A m g := by
  have a := Chart.hasJets (P := P.chart) h g; have b := Chart.hasJets h g
  have e : F.subst (P.c ·) 0 = stretch fun i : F.scale => P.c i.1 := by funext i p; simp only [subst, stretch, Pi.zero_apply]
  have w := F.isOper_subst (F.int_mem P.c) (zero_mem _)
  rw [Chart.dilate, e] at i ⊢; rw [e] at w
  refine eq_of_le_of_rk_le (stretch_jets (d := fun i : F.scale => (P.c i.1 : Qbar)⁻¹) w
    (fun _ s => F.integral_pow (F.inv_mem P.unit) s) ?_ a b (fun k => ?_) m.cast_nonneg (by simp)) ?_
  · exact eventually_along.2 (P.unit.mono fun i n => .of_forall fun _ => inv_mul_cancel₀ (Int.cast_ne_zero.2 fun e => n (e ▸ dvd_zero _)))
  · refine eventually_along.2 (P.unit.mono fun i n => .of_forall fun _ => ?_)
    rw [Polys.row_pt, Polys.row_pt, mul_div_cancel₀ _ (Int.cast_ne_zero.2 fun e : P.c i = 0 => n (e ▸ dvd_zero _))]; simp
  · rw [Lin.Map.rk_image_eq _ _ i, a.rk_jets m.cast_nonneg (by simp), b.rk_jets m.cast_nonneg (by simp)]

variable {P : F.Polys}

theorem Polys.System.continuous_dir {A B} (h : P.System A B) (z) : Continuous fun g => A (F.dir g z) :=
  Metric.continuous_iff'.2 fun g _ p => (((continuous_mul_const g⁻¹).tendsto' g 1 (by simp)).eventually (B.moves_mem (half_pos p))).mono fun _ m =>
    lt_of_le_of_lt (by simpa using h.near g z (half_pos p) m) (half_lt_self p)

variable {J : Type} [Countable J] {A : J → F.Pt → F.K.Sub Unit} {k : SubField F.K.Res} (h : P.Ground A k)
include h

theorem Polys.Ground.kernel (v : ℕ) (w α t) : k (P.line.kernel (Fin v) w α t) := by
  convert k.inf (h.steps.polys v w) (h.steps.zeros v α t); exact congrArg _ P.line.kernel_eq_ker.symm

theorem Polys.Ground.hasRoots (g : ℕ → G) {α : Qbar} (n : α ≠ 0) : ∀ᶠ c in F.general, ∀ (u) (E : SubField F.K.Res), k ≤ E →
    (∀ j m g, E ((Chart.mk P c u).jets (A j) m g)) → ∃ N, E.HasRoots N ∧ IsPart N ∧ ∀ x : J × ℕ, N (Chart.values ⟨P, c, u⟩ (A x.1) (g x.2) α) := by
  rw [general, eventually_comap, Filter.Eventually, mem_cocountable]
  set Bad : Set (Germ (F.𝒰 : Filter F.I) ℤ) := _ᶜ with e
  by_contra many
  have : Infinite Bad := Set.infinite_coe_iff.2 fun f => many f.countable
  have bad (x : Bad) := e.subset x.2
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at bad
  choose c r u E l jets bad using bad
  let o : WithZero Bad → F.I → Qbar := WithZero.recZeroCoe 0 fun x => Chart.origin ⟨P, c x, u x⟩ α
  let c' : WithZero Bad → F.I → ℤ := WithZero.recZeroCoe 0 c
  have solves (a) : F.Solves (o a) fun i => -(c' a i * α) := by
    induction a with
    | zero => simpa [o, c'] using! Solves.int (F := F) 0
    | coe x => exact (Chart.over_origin ⟨P, c x, u x⟩ α).2
  have O : F.Origins o := ⟨rfl, fun a => (solves a).1, fun a b d => by
    have : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c' b i - c' a i := by
      induction a <;> induction b
      exacts [(d rfl).elim, by simpa [c'] using u _, by simpa [c'] using u _, F.𝒰.eventually_not.2 fun h =>
        d (congrArg _ (Subtype.ext (by rw [← r, ← r]; exact Germ.coe_eq.2 (h.mono fun _ => Int.modEq_of_dvd))))]
    refine (solves a).apart (solves b) ?_ (this.mono fun i h e => h (by simp [show c' a i = c' b i by simpa [n] using e]))
    convert mul_mem (F.inv_mem this) (F.const_mem α⁻¹); ext i; simp only [Pi.inv_apply, Pi.mul_apply, ← mul_inv]; congr 1; simp; ring⟩
  have : Infinite (WithZero Bad) := inferInstanceAs (Infinite (Option Bad))
  choose B s using h.system
  obtain ⟨ψ, cut⟩ : ∃ ψ, lift ψ 0 = 0 := ⟨-Angle.lift 0, by simp [lift]⟩
  have good := hasRoots_orbit h.part h.rich (fun x : J × ℕ => ((Chart.isSystem (P := P.chart) (s x.1) O (g x.2)).taylor ψ).1) fun x =>
    (h.finite x.1).imp fun _ h => ⟨h.1, fun z => by unfold fnOf; split; exacts [Class.bot _, Point.on _ (h.2 _)]⟩
  refine many (Set.countable_univ_iff.1 (.mono ?_ ((mem_cocountable.1 good).preimage WithZero.coe_injective)))
  refine fun x _ good => bad x ?_
  have isAt := Chart.isAt ⟨P, c x, u x⟩ P.chart.agrees O (a := x) (Chart.over_origin _ α)
  have roots := good (fun _ _ => by unfold fnOf; split; exacts [Class.bot _, h.old _ _])
    ⟨E x, α, _, isAt, h.rich.packings.mono (l x), fun v w t => l x (h.kernel v w α t)⟩ (l x) fun j v θ => by
    rw [jetOf, Lin.Map.image_left]
    exact Class.left _ ((Chart.dilate_jets (P := ⟨P, c x, u x⟩) (s j.1) (isAt v).bijective.1 _).symm ▸ jets ..)
  refine ⟨_, roots, h.part.sup ?_, fun j => ?_⟩
  · rw [SubField.gen, iSup_prod]
    simp only [fnOf, WithZero.coe_ne_zero, ↓reduceIte]
    exact .iSup fun j => .of_separable ((TopologicalSpace.isSeparable_range (ValuedField.red.continuous.comp ((s j.1).continuous_dir (o x)))).mono
      (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩)) fun _ => (h.finite j.1).imp fun _ h => ⟨h.1, Point.on _ (h.2 _)⟩
  have mem (B : (J × ℕ) × Angle → F.K.Res.Sub Unit) {X} (e : B (j, 0) = X) : k.adjoin B X := e ▸ k.adjoin_self B _
  refine mem _ ?_
  simp [fnOf, cut, o]

theorem Polys.Ground.exists_galois : ∀ᶠ c in F.general, ∀ (u) (E : SubField F.K.Res), k ≤ E → (∀ j m g, E ((Chart.mk P c u).jets (A j) m g)) →
    ∃ N, IsGaloisExt E N ∧ (IsPart E → IsPart N) ∧ ∀ j g, ∀ α ≠ 0, N (Chart.values ⟨P, c, u⟩ (A j) g α) := by
  obtain ⟨g, dense⟩ := TopologicalSpace.exists_dense_seq G
  filter_upwards [eventually_countable_forall.2 fun α : {α : Qbar // α ≠ 0} => h.hasRoots g α.2] with c r u E l jets
  choose N r part mem using fun α => r α u E l jets
  refine ⟨_, isGaloisExt_iSup (h.rich.packings.mono l) r, fun p => p.sup (.iSup part), fun j x α n => ?_⟩
  obtain ⟨B, s⟩ := h.system j
  have : Continuous fun g => Chart.values ⟨P, c, u⟩ (A j) g α := ValuedField.red.continuous.comp (s.continuous_dir _)
  have closed (N : SubField F.K.Res) : IsClosed {g | N (Chart.values ⟨P, c, u⟩ (A j) g α)} := (N.closed Unit).preimage this
  exact dense.induction_on x (closed _) fun m => SubField.sup_right (SubField.mem_iSup ⟨α, n⟩ (mem _ (j, m)))

end RankTwoForms.Points.Far
