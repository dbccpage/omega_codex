import Gln.GaussianModel.RationalPoints.Scalars.Field
import Gln.GaussianModel.RationalPoints.Scalars.ExtensionsAndLimits

noncomputable section
namespace GaussianFoundations.Points
open Filter Lin.Sub Lin.Map Cardinal
variable {k : Type} [Field k] {L L' : Lin} [World L] [World L']

private theorem isAlgClosed_germ [IsAlgClosed k] (𝒰 : Ultrafilter ℕ) : IsAlgClosed (Germ (𝒰 : Filter ℕ) k) := .of_exists_root _ fun p m i => by
  obtain ⟨q, rfl, d, m⟩ := p.lifts_and_degree_eq_and_monic (f := Germ.coeRingHom _) (Polynomial.map_surjective _ Quot.mk_surjective p) m
  choose x e using fun n => IsAlgClosed.exists_root (q.map (Pi.evalRingHom _ n)) (by rw [m.degree_map, d]; exact i.degree_pos.ne')
  refine ⟨Germ.coeRingHom _ x, ?_⟩
  rw [Polynomial.eval_map_apply, show q.eval x = 0 from funext fun n => (q.eval_map_apply (Pi.evalRingHom _ n) x).symm.trans (e n), map_zero]

private theorem mk_germ [Countable k] [CharZero k] : #(Germ (hyperfilter ℕ : Filter ℕ) k) = 𝔠 := by
  refine le_antisymm (mk_quotient_le.trans (by simp)) (le_trans (by simp) (mk_le_of_injective (α := ℕ → Bool)
    (f := fun f => Germ.ofFun (l := hyperfilter ℕ) fun n => (Encodable.encode ((List.range n).map f) : k)) fun f g e => funext fun i => ?_))
  obtain ⟨n, e, l⟩ := ((Germ.coe_eq.1 e).and (Nat.hyperfilter_le_atTop (eventually_gt_atTop i))).exists
  exact List.map_inj_left.1 (by simpa using e) i (List.mem_range.2 l)

variable [Module k L.M] [Scalars k L]

variable (k) in
theorem exists_limScalar (Λ : Limit.Power L L') :
    ∃ j : Germ (hyperfilter ℕ : Filter ℕ) k →+* ScalarField L', ∀ a : ℕ → k, Λ.To (fun n => scalar L (a n)) (scalar L' (j a)) := by
  have b (a : ℕ → k) : ∀ᶠ n in hyperfilter ℕ, Bdl (scalar L (a n)) ∧ ht (scalar L (a n)) / 1 ≤ 0 :=
    .of_forall fun n => ⟨Bdl.scalar _, by simp [(Neutral.scalar (L := L) (a n)).2]⟩
  have r (a : ℕ → k) (x y) : (family fun n => scalar L (a n)).Rel x y ↔ (fun i n => a n • x i n) = y :=
    ⟨fun h => funext₂ fun _ n => (mem_scalar.1 (h n)).symm, fun h n => mem_scalar.2 (congrFun₂ h () n).symm⟩
  let ρ : (ℕ → k) →+* (Lin.product fun _ : ℕ => L).Map Unit Unit :=
    .mk' ⟨⟨fun a => ⟨_, _, r a⟩, Lin.Map.ext fun _ => funext₂ fun _ _ => one_smul ..⟩, fun _ _ => Lin.Map.ext fun _ => funext₂ fun _ _ => mul_smul ..⟩
      fun _ _ => Lin.Map.ext fun _ => funext₂ fun _ _ => add_smul ..
  have g a : (ρ a).graph = family fun n => scalar L (a n) := rel_ext fun x y => rel_graph.trans (r a x y).symm
  have c a := Λ.exists_lim_of_on Set.countable_empty (fun _ => Class.scalar ..) (.of_ht_le (b a))
  have m a : Λ.converging.toClass.HasMap (ρ a) := by simp only [Class.HasMap, g, Families.toClass_apply, term_family]; exact c a
  let σ := (Λ.toUltraOn.partialLim.onSubring Unit).comp (ρ.codRestrict _ m)
  have t (a : ℕ → k) : Λ.To (fun n => scalar L (a n)) (σ a).graph := by
    rw [show (σ a).graph = Λ.toUltraOn.partialLim (ρ a).graph from PHom.graph_onMap _ (m a)]
    simp only [g, UltraOn.partialLim_apply, term_family]; exact Classical.epsilon_spec (c a)
  let j := ScalarField.lift σ (fun a => neutral_iff_le.2 ((t a).ht_le (b a))) fun a =>
    ⟨∅, le_rfl, by simp, fun g _ => (Λ.to_perm g (t a)).unique (by simpa only [Lax.map_scalar] using t a)⟩
  replace t (a : ℕ → k) : Λ.To (fun n => scalar L (a n)) (scalar L' (j a)) := (j a).graph_toMap ▸ t a
  clear_value j
  have l : RingHom.ker (Germ.coeRingHom (R := k) (hyperfilter ℕ)) ≤ RingHom.ker j := fun a z =>
    (scalar_injective ((t a).unique ((t 0).congr ((Germ.coe_eq.1 z).mono fun n e => by rw [e]; rfl)))).trans (map_zero j)
  have s : Function.Surjective (Germ.coeRingHom (R := k) (hyperfilter ℕ : Filter ℕ)) := Quot.mk_surjective
  obtain ⟨i, rfl⟩ : ∃ i : _ →+* _, i.comp (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) = j := ⟨_, RingHom.liftOfSurjective_comp _ s ⟨j, l⟩⟩
  exact ⟨i, t⟩

variable [CharZero k]

variable (k) in
theorem nonempty_complex [IsAlgClosed k] (Λ : Limit.Power L L') : Nonempty (ℂ →+* ScalarField L') := by
  let j := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] k).toRingHom
  let _ := Module.compHom L.M j
  have := Scalars.restrict (L := L) j fun _ _ => rfl
  have : Countable (AlgebraicClosure ℚ) := mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ _).trans (by simp))
  let K := Germ (hyperfilter ℕ : Filter ℕ) (AlgebraicClosure ℚ)
  have : IsAlgClosed K := isAlgClosed_germ _
  have : CharZero K := ⟨fun _ _ e => Nat.cast_injective (Germ.const_inj.1 e)⟩
  obtain ⟨j, -⟩ := exists_limScalar (AlgebraicClosure ℚ) Λ
  exact (IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := K) (by simp [aleph0_lt_continuum]) (Cardinal.eq.1 (by simp [K, mk_germ]))).map
    fun e : ℂ ≃+* K => j.comp e.toRingHom

theorem exists_module_complex (k : Type) [Field k] [Ground k] [Module k L'.M] [Scalars k L'] (j : ℂ →+* ScalarField L') :
    ∃ (_ : Module ℂ L'.M), Scalars ℂ L' ∧ ∀ x : L'.M, Complex.I • x = (Ground.i : k) • x := by
  obtain ⟨j, e⟩ : ∃ j : ℂ →+* ScalarField L', j .I = .of k L' Ground.i := by
    obtain e | e := sq_eq_sq_iff_eq_or_eq_neg (a := j .I) (b := .of k L' Ground.i) |>.1 (by simp [-map_pow, ← map_pow, Ground.i_sq])
    exacts [⟨j, e⟩, ⟨j.comp (starRingEnd ℂ), by simp [e]⟩]
  let _ := Module.compHom L'.M j
  exact ⟨_, .restrict j fun _ _ => rfl, fun x => congrArg (· • x) e⟩

variable (k L) in
theorem exists_complex [Ground k] : ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (_ : Module k L'.M) (_ : Scalars k L') (_ : Module ℂ L'.M),
    Scalars ℂ L' ∧ φ.KeepsScalars k ∧ φ.Conservative ∧ ((Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps) ∧
      ∀ x : L'.M, Complex.I • x = (Ground.i : k) • x := by
  obtain ⟨L', _, ⟨Λ⟩⟩ := Limit.exists_power L
  obtain ⟨_, s, keeps⟩ := Λ.emb.exists_scalars k
  obtain ⟨_, c, e⟩ := exists_module_complex k (nonempty_complex k Λ).some
  exact ⟨L', _, Λ.emb, _, s, _, c, keeps, Λ.keeps.conservative Λ.natural, fun h => Λ.hasSwaps_neutral fun _ => h, e⟩

end GaussianFoundations.Points
