import Gln.GaussianModel.Varieties.Fibre.LargePlace.IntersectionNumbers
import Gln.GaussianModel.Varieties.Fibre.LargePlace.Rank
import Gln.GaussianModel.Cohomology.Motive.PairingNondegeneracy

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology Module RamanujanBound RamanujanBound.Variety Function Finset GaussianCohomology GaussianFoundations.Laurent Contract ClassSpace Jets

variable {A R : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R]
  {P : Factor} {m : ℕ} {X : Variety A} [e : Embedded X (P.power m)] [base : Base X] {Z : Variety Qbar} [e' : Embedded Z (P.power m)] [Z.IsSmooth]

theorem exists_dot {Z : Variety Qbar} [Z.Projective] [Z.IsSmooth] (ℓ : Dual ℝ (ClassSpace Z R)) : ∃ x, ∀ y, x ⬝ y = ℓ y :=
  ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (dot (X := Z) (R := R)).toLinearMap₁₂) Subspace.dual_finrank_eq.symm).1
    ((injective_iff_map_eq_zero _).2 fun x z => Motive.eq_zero_of_dot x (LinearMap.congr_fun z)) ℓ).imp fun _ => LinearMap.congr_fun

theorem chi_cap_push {K Λ : NeumannAlg Qbar} (P : Pairing Qbar R K Λ) {Z Y : Variety Qbar} [Z.Projective] [Z.IsSmooth] [Y.Projective] [Y.IsSmooth] (f : Map Z Y) [f.Linear] (x y) :
    chi (cap P (.id Y) x (ClassSpace.push f y)) = (chi ∘L (cap P (.id Z)).flip y : ClassSpace Z R →L[ℝ] ℝ).1 (pull f x) := by
  rw [← push_cap, chi_push]; simp [cap_pull]

theorem Carried.smul {Y : Variety Qbar} [Y.Projective] [Y.IsSmooth] {f : Map Z Y} [f.Linear] {x : ClassSpace Y R} {r} (c : ℝ) : Carried f x r → Carried f (c • x) (c * r) :=
  fun ⟨w, n, z⟩ => ⟨c • w, by simpa only [smul_sub, mul_smul] using n.smul c, by simp [z]⟩

theorem Carried.sum {ι : Type} {Y : Variety Qbar} [Y.Projective] [Y.IsSmooth] {f : Map Z Y} [f.Linear] {x : ι → ClassSpace Y R} {r : ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Carried f (x i) (r i)) : Carried f (∑ i ∈ s, x i) (∑ i ∈ s, r i) := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons i s _ ih => rw [forall_mem_cons] at h; rw [sum_cons, sum_cons]; exact h.1.add (ih h.2)

theorem permute_inv_system {k : Type} [CommRing k] {X : Variety k} (e : Embedded X (P.power m)) (σ : Equiv.Perm (Fin m)) (i j) :
    (e.permute σ⁻¹).ring ((e.system (σ i)).val j) = (e.system i).val j ^ 1 := by
  rw [e.permute_system, pow_one]; exact congrArg (fun i => (e.system i).val j) (σ.symm_apply_apply i)

theorem AnnihilatesPositiveDegrees.jets {S : Blocks} {X : Variety A} [e : Embedded X S] [Base X] {E : X.Mod} {u v a x n} (h : AnnihilatesPositiveDegrees E (x ^ n)) (nice : Nice E) (k : x ∈ X.deg (e.unit v)) (r : Roomy X a)
    (pos : ∀ i, 0 < u i) : ∀ {w}, (∀ d ∈ w, 2 * a ≤ d) → AnnihilatesPositiveDegrees ((jetsOf X u a w).obj E) (x ^ (n + w.length * (∑ i, u i + 1)))
  | [], _ => by simpa [jetsOf]
  | d :: w, l => by
    rw [List.forall_mem_cons] at l
    refine .push _ ?_ (fun _ _ => congrArg Prod.fst) fun _ c => e.mem_cone_prod.2 ⟨c, zero_mem _⟩
    rw [map_pow, List.length_cons, add_one_mul, ← add_assoc]
    refine (h.jets nice k r pos l.2).thicken _ ((r.thicken pos (by omega)).nice ((r.jets pos l.2).nice nice)) ((X.fst X).map_mem k)
      (e.mem_cone_prod.2 ⟨e.unit_mem_cone v, zero_mem _⟩) fun j => ⟨v, ?_⟩
    rw [cross_id, Ideal.map_id]
    exact Ideal.mem_span_singleton_sup.2 ⟨_, _, swap_sub_mem e j k, add_sub_cancel ..⟩

variable {G : Local A} {V : Primes G} (s : Residue R V) {L : Layout ((P.power m).prod (P.power m)) G} {N : G.I → ℕ} {τ c : ℝ} {a b o : ℕ} (hu : L.u = (N · • 1))
  (large : Tendsto N G.filter atTop) (ratio : Tendsto (fun j : V.I => (V.p j / N j.1 : ℝ)) V.filter (𝓝 τ)) (scaled : Scaled V.p (L.u ·.1))
  (roomy : TwistLargeForKernels (X.prod X) a) [NeZero m] {w : List ℕ} (letters : ∀ d ∈ w, 2 * a ≤ d) (hc : c ∈ Set.Ioc 0 1)
include hu large ratio scaled roomy letters hc

set_option maxHeartbeats 500000 in
variable (Z) in
theorem Residue.exists_carried {σ} {g : V.I → _} (big : Big V.p (fun j => Blocks.vol _ (L.u j.1 ·)) fun j => ((X.prod X).O.quot (e.graph 1 σ ^ ⌈c * N j.1⌉₊)).twist (g j)) :
    ∃ y, Carried ((Map.id Z).pair (e'.permute σ⁻¹)) y (c ^ (m * P.d) / (m * P.d).factorial * (∏ _ : Fin m ⊕ Fin m, (1 : ℝ) ^ P.d / P.d.factorial) ^ w.length * τ ^ (m * P.d)) ∧
      ∀ x : ClassSpace (Z.prod Z) R, s.value x (fun j => (jetsOf _ (L.u j.1) a w).obj (((X.prod X).O.quot (e.graph 1 σ ^ ⌈c * N j.1⌉₊)).twist (g j)))
        (fun j => b • e.two.unit (L.u j.1)) L (0 :: w) = x ⬝ y := by
  have H := s.power L (0 :: w)
  let E (j : V.I) := ((jetsOf _ (L.u j.1) a w).obj (((X.prod X).O.quot (e.graph 1 σ ^ ⌈c * N j.1⌉₊)).twist (g j))).twist (b • e.two.unit (L.u j.1))
  have unit (i k) : L.u i k = N i := by simp [hu]
  have B : Big V.p (size fun j : V.I => (L.power (0 :: w)).w j.1) E := by
    convert (big.jets scaled roomy.1 letters).twist ((scaled.slow _).smul b); exact (card_power ..).trans (pow_succ' ..)
  obtain ⟨y, eq⟩ := H.exists_push (E := E) ((Map.id Z).pair (e'.permute σ⁻¹)) (Z.fst Z) (fun g => ⟨(g, 0), add_eq_left.2 (e'.permute σ⁻¹).deg.map_zero⟩) (.range (e.equation 1 σ)) (Set.forall_mem_range.2 fun t => by
    have k : e.equation 1 σ t ∈ (X.prod X).deg (e.two.unit (Sum.elim (Pi.single t.1 1) (Pi.single (σ t.1) 1))) :=
      (X.prod X).O.mem_of_eq (e.equation_mem 1 σ t) (Prod.ext ((one_smul ..).trans (e.unit_single _).symm) (e.unit_single _).symm)
    obtain ⟨d, ge⟩ := scaled.ge
    refine ⟨⟨_, k⟩, d + w.length * (∑ _ : Fin m ⊕ Fin m, d + 1), fun j => ⟨_, ?_, fun _ h => AnnihilatesPositiveDegrees.jets (n := ⌈c * N j.1⌉₊) ?_ (big.nice j) k roomy.1 (L.pos _) letters _
      (add_mem h (e.two.smul_mem_cone ..))⟩⟩
    · rw [add_mul, mul_assoc, add_one_mul, sum_mul]; gcongr
      exacts [(Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) hc.2)).trans (unit _ (.inl 0) ▸ ge j _), ge .., (H.prime j).pos]
    · rintro _ - ⟨f⟩ -; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right f _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self t)) _))) fun z h f k =>
    have ⟨u, n, k⟩ := e'.exists_mul_mem_graph (permute_inv_system e' σ) z k
    (z.isPrime.mem_or_mem (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 h) ((e.map_graph 1 σ e').ge k))).resolve_left n
  let r (j : V.I) := ⌈c * N j.1⌉₊.multichoose (m * P.d) * Size.rank ⟨L.u j.1, _, L.pos _, le_rfl⟩ ^ w.length
  have stage (j : V.I) := have := Fact.mk (V.prime j); let := (s.field j).choose; let K := (exists_hard (AlgebraicClosure (ZMod (V.p j)))).choose
    let : OpField K := (exists_hard _).choose_spec.choose; let : Algebra (AlgebraicClosure (ZMod (V.p j))) K := (exists_hard _).choose_spec.choose_spec.choose
    let := Algebra.compHom K (algebraMap (ZMod (V.p j)) (AlgebraicClosure (ZMod (V.p j))))
    have : IsScalarTower (ZMod (V.p j)) (AlgebraicClosure (ZMod (V.p j))) K := .of_algebraMap_eq' rfl
    let f := (P.power m).embedded (ZMod (V.p j)); have h := f.smooth_of_jacobian fun i => (base.jacobian i).tower _; have := h.1
    exists_basis_mod (X := X) (f := f) (K := K) (r := r j) (φ := f.permute σ⁻¹) (s.field j).choose_spec (B.nice j) <| by
      rw [Nat.cast_mul, Nat.cast_pow, ord_congr (Map.pullTwist ..), ← twist_ord]
      refine (roomy.1.carried (s.field j).choose_spec (L.pos _) (big.nice j) ?_ letters).twist _
      rw [ord_congr (Map.pullTwist ..), ← twist_ord, ord_congr (pullQuot _ ((Ideal.map_pow ..).trans (congrArg (· ^ _) (e.map_graph 1 σ f))))]
      convert (carried_pow K (h.2.prod h.2) h.2 (f.graph_le (permute_inv_system f σ)) (fun x _ => f.exists_mul_mem_graph (permute_inv_system f σ) x) _).twist _
      obtain ⟨t, z⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (mul_pos hc.1 (Nat.cast_pos.2 (unit j.1 (.inl 0) ▸ L.pos ..))))
      rw [z, Nat.sum_range_multichoose, Nat.multichoose_eq, dim_power]; congr 1; omega
  choose v ind using (stage · |>.1)
  choose u mem lift using fun j k => ((X.fst X).bijOn_fromPush (E j) (V.p j • e.unit ((P.power m).width • 1))).surjOn (by rw [e.unit_times]; exact (v j k).2)
  replace large := large.comp V.tendsto
  have lim := ((tendsto_choose large ((tendsto_nat_ceil_mul_div_atTop hc.1.le).comp (tendsto_natCast_atTop_atTop.comp large)) (m * P.d)).mul
    ((tendsto_finsetProd (univ : Finset (Fin m ⊕ Fin m)) fun k _ => tendsto_choose (t := (L.u ·.1 k)) (x := 1) large
      (tendsto_const_nhds.congr fun j => by simp [← unit _ k, (L.pos _ k).ne']) P.d).pow w.length)).mul (ratio.pow (m * P.d))
  have rank := fun z => H.cap_zeroCycle (z := z) s.pair (e'.smooth_of_jacobian fun i => (base.jacobian i).tower _).2 B.fst (by
    rw [Action.Ratio, Primes.Sees.filter]
    refine lim.congr fun j => ?_
    rw [card_power, prod_div_distrib, ← Nat.cast_prod, show ∏ k, (L.u j.1 k).multichoose P.d = Size.rank ⟨L.u j.1, _, L.pos _, le_rfl⟩ from
      prod_congr rfl fun k _ => by rw [Nat.multichoose_eq, Nat.sub_add_comm (L.pos _ k)]; cases k <;> rfl]
    obtain ⟨n, z⟩ : ∃ r, Size.rank ⟨L.u j.1, _, L.pos _, le_rfl⟩ = r := ⟨_, rfl⟩
    simp only [r, z]
    simp [unit, dim_power, Blocks.vol, div_pow]; ring) (fun j k => ⟨_, mem j k⟩)
    (fun j h line x ⟨y, z⟩ => ind j h line x ⟨(X.fst X).fromPush _ y, by
      simpa only [Map.fromPush_smul, map_sum, LinearMap.map_smulₛₗ, map_pow, lift] using! congr((X.fst X).fromPush _ $z)⟩)
    fun j k line => by simpa only [((X.fst X).pushLinearEquiv (E j) _).finrank_eq, Nat.cast_mul (r j), Nat.cast_pow] using! (stage j).2 k line
  rw [H.cl_fst Z B, eq, ClassSpace.push_push] at rank
  simp only [Map.fst_pair, push_id] at rank
  obtain ⟨t, val⟩ := exists_dot (chi ∘L (cap s.pair (.id Z)).flip y : ClassSpace Z R →L[ℝ] ℝ).1
  refine ⟨_, ⟨t, RankZero.isNilpotent (fun v => ?_) (e'.smooth_of_jacobian fun i => (base.jacobian i).tower _).2, rfl⟩, fun x => ?_⟩
  · have := (val _).trans (rank _ (Submodule.subset_span ⟨v.pt, v.isMax_pt, rfl⟩))
    rw [← chi_smul_one (pull _ _), ← mul_one (pull _ _), ← dot_def, ← dot_push, push_fromPoint]
    simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, this, dot_def 1, one_mul, smul_eq_mul, sub_self, zero_smul]
  · rw [dot_push, dot_comm, val, Residue.value, eq]; exact chi_cap_push ..

end GaussianVarieties.Fibre
