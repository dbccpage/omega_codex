import Gln.GaussianModel.Varieties.Transfer.SolutionKernel
import Gln.GaussianModel.Varieties.Transfer.Symmetry
noncomputable section
namespace GaussianVarieties.Transfer
open Matrix Filter Topology Contract GaussianCohomology MulOpposite
open GaussianFoundations.Laurent (OpField)
open Jets (rlen)
open Fintype (card)
open scoped Kronecker
attribute [local irreducible] mrank rdim Problem.sol Germs.dim
variable {A F R E T I J L α 𝒪 K : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Rational A] [Fintype J] [Fintype α] [Fintype L] [DecidableEq L]
  [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Ring E] [Algebra Qbar E] [CommRing 𝒪] [Field K] [Algebra 𝒪 K] [Algebra K Qbar] {S : Blocks}
  {m : J → S.Mark} {a : S.ι → ℝ}

def Steady : Prop := ∀ {L α β : Type} [Fintype L] [DecidableEq L] [Fintype α] [Fintype β] (A : Formula (L × Qbar × ℝ) α β), ∃ r, Tendsto (plainRank Qbar · A) atTop (𝓝 r)

theorem plainRank_bar {β : Type} [Fintype β] (w) (A : Formula (L × 𝒪 × ℝ) α β) :
    plainRank K w A = plainRank Qbar w (A.map (Sum.map (fun s => (s.1, toBar 𝒪 K s.2.1, s.2.2)) id)) := by
  have : subst (Line.jet fun _ => w) (A.map (Sum.map (fun s => (s.1, toBar 𝒪 K s.2.1, s.2.2)) id)) = (subst (Line.jet fun _ => w) A).map (toBar 𝒪 K).mapMatrix := ext fun a b => by
    simp only [subst, map_apply]
    cases A a b; exacts [(jet_map' (toBar 𝒪 K) ..).symm, (map_intCast ((toBar 𝒪 K).mapMatrix (m := L → Fin w)) _).symm]
  rw [plainRank, plainRank, this, ← rank_map (algebraMap K Qbar)]; congr 3

theorem Course.Reads.restrict {Λ : Type} [Ring Λ] [Norm Λ] [Neumann Λ] {l : Ultrafilter I} {C : Course m a l} {b x c r} {f : J → α → Λ} (h : C.Reads (𝒪 := Qbar) Qbar b x c f r)
    (pos : 0 < b) (steady : Steady) : C.Reads K b (fun s => x (s.1, toBar 𝒪 K s.2.1, s.2.2)) (c <| toBar 𝒪 K ·) f r ∧
      ∀ (k) {α β : Type} [Fintype α] [Fintype β] (A : Formula _ α β), Tendsto (plainRank K · A) atTop (𝓝 (mrank (subst (fun s => x (⟨k, s.1⟩, toBar 𝒪 K s.2.1, s.2.2)) A))) := by
  obtain ⟨e, e₀, conj, fixed, like, hρ, size, width, 𝒜, comm, lines, scalars, exact, rank⟩ := h
  refine (and_iff_right_of_imp fun h => ?_).2 fun k α β _ _ A => ?_
  · exact .mk (fun k => (e k).comp (toBar 𝒪 K)) (e₀.comp (toBar 𝒪 K)) (fun k => congr(($(conj k)).comp (toBar 𝒪 K))) (fun k h => by rw [fixed k h]) like hρ size width 𝒜 comm
      (fun _ => lines _) (fun _ => scalars _) (fun k _ _ _ _ A => (h k A).comp (tendsto_natCast_atTop_iff.1 ((C.moving k k.2).1.num pos (width k)))) rank
  obtain ⟨r, t⟩ := steady (A.map (Sum.map (fun s => (s.1, toBar 𝒪 K s.2.1, s.2.2)) id))
  obtain rfl := tendsto_nhds_unique (t.comp (tendsto_natCast_atTop_iff.1 ((C.moving k k.2).1.num pos (width k)))) (exact k _)
  simpa only [← plainRank_bar, subst, Matrix.map_map, Sum.elim_comp_map] using! t

theorem Estimate.value_unit {Λ : Type} [Ring Λ] [Norm Λ] [Neumann Λ] (E : Estimate 𝒪 J S) (x c) {f f' : J → α → Λ}
    (h : ∀ j, ∃ z : Λˣ, (∀ s, Commute (x s) z.1) ∧ ∀ a, f' j a = f j a * z) : E.value x c f' = E.value x c f := by
  choose z comm e using h
  rw [value, value, codim, codim, iInf_congr fun j : J × E.Φ => Submodule.ext fun v => ?_]
  have key {z : Λ} (c : ∀ s, Commute (x s) z) (T : Term _) : ∀ y ∈ T.eval (right x), y * z ∈ T.eval (right x) := by
    induction T with
    | top | bot => simp
    | ker s => simp +contextual [(c s).symm.right_comm]
    | range s => rintro _ ⟨y, rfl⟩; exact ⟨y * z, (c s).symm.right_comm y⟩
    | sup _ _ a b => exact (Submodule.forall_mem_sup ..).2 fun _ m _ n => add_mul _ _ z ▸ Submodule.add_mem_sup (a _ m) (b _ n)
    | inf _ _ a b => exact fun y m => ⟨a y m.1, b y m.2⟩
  simp only [Submodule.mem_comap, Fintype.linearCombination_apply, e, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
  exact ⟨fun m => by simpa using key (fun s => (comm j.1 s).units_inv_right) _ _ m, key (comm j.1) _ _⟩

theorem Rational.eq (e : A →+* Qbar) : e = algebraMap A Qbar := RingHom.ext fun a => by
  obtain ⟨r, h⟩ := Rational.out a
  have : a * r.den = r.num := Rational.injective (by simp [h, Rat.cast_def])
  rw [h, Rat.cast_def, eq_div_iff (by simp)]; simpa using congrArg e this

variable (A m) in
theorem exists_ring : ∃ (𝒪 K : Type) (_ : CommRing 𝒪) (_ : IsDedekindDomain 𝒪) (_ : Field K) (_ : Algebra 𝒪 K) (_ : IsFractionRing 𝒪 K) (_ : Algebra K Qbar) (_ : CharZero K)
    (_ : Algebra A 𝒪) (_ : Module.Finite A 𝒪), Finite (K →+* Qbar) ∧ ∀ j k, Over K (m j k) := by
  classical
  have := (faithfulSMul_iff_algebraMap_injective A Qbar).2 Rational.injective
  let := FractionRing.liftAlgebra A Qbar
  have := (algebraMap (FractionRing A) Qbar).charZero
  choose P hP span using fun j k t => exists_gen ((m j k).get t).1
  let s := ⋃ (j) (k) (t) (f : P j k t), (f.1.coeffs : Set Qbar)
  let K := IntermediateField.adjoin (FractionRing A) s
  have : FiniteDimensional (FractionRing A) K := IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsIntegral.isIntegral (R := ℚ) x).tower_top
  refine ⟨integralClosure A K, K, inferInstance, integralClosure.isDedekindDomain A (FractionRing A) K, inferInstance, inferInstance,
    integralClosure.isFractionRing_of_finite_extension (FractionRing A) K, inferInstance, inferInstance, inferInstance, IsIntegralClosure.finite A (FractionRing A) K _,
    .of_surjective (AlgHom.toRingHom (R := FractionRing A)) fun e => ⟨⟨e, RingHom.congr_fun (IsLocalization.ringHom_ext (j := e.comp _) (nonZeroDivisors A)
      ((Rational.eq _).trans (Rational.eq _).symm))⟩, rfl⟩, fun j k t => ?_⟩
  obtain ⟨P', -, e⟩ := Finset.subset_set_image_iff.1 (show ↑(P j k t) ⊆ MvPolynomial.map (algebraMap K Qbar) '' .univ from fun f (h : f ∈ P j k t) => Set.image_univ.ge
    (MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun x c => ⟨⟨x, IntermediateField.subset_adjoin _ _ (by simp only [s, Set.mem_iUnion]; exact ⟨j, k, t, ⟨f, h⟩, c⟩)⟩, rfl⟩))
  exact ⟨P', fun f h => (hP j k t _ (e ▸ Finset.mem_image_of_mem _ h)).imp fun _ => .of_map (RingHom.injective _), by rw [Ideal.map_span, ← Finset.coe_image, e, span]⟩

variable (A) in
theorem exists_order [Algebra A 𝒪] [Module.Finite A 𝒪] (e : J → 𝒪 →+* Qbar) : ∃ B : Subalgebra A Qbar, Module.Finite A B ∧ ∀ j x, e j x ∈ B :=
  let f (j) : 𝒪 →ₐ[A] Qbar := ⟨e j, RingHom.congr_fun (Rational.eq ((e j).comp _))⟩
  ⟨Finset.univ.sup fun j => (f j).range, Finset.sup_induction (p := fun B : Subalgebra A Qbar => Module.Finite A B) inferInstance (fun _ _ _ _ => Subalgebra.finite_sup ..)
    fun j _ => Module.Finite.range (f j).toLinearMap, fun j x => Finset.le_sup (f := fun j => (f j).range) (Finset.mem_univ j) ⟨x, rfl⟩⟩

theorem Over.map_eq {X : Factor} {m : X.Mark} (h : Over K m) {σ τ : Qbar →+* Qbar} (e : σ.comp (algebraMap K _) = τ.comp (algebraMap K _)) (n) :
    (exps m n).map (MvPolynomial.map σ) = (exps m n).map (MvPolynomial.map τ) := by
  choose P _ k using h
  have : exps m n = (sat (power P n ⊔ ideal K X.eqs)).map (MvPolynomial.map (algebraMap K Qbar)) := by
    rw [map_sat, Ideal.map_sup, map_ideal, power, ← Ideal.mapHom_apply, map_prod]; simp [exps, Ideal.map_pow, k]
  rw [this, Ideal.map_map, Ideal.map_map]; exact congrArg (Ideal.map · _) (RingHom.ext fun _ => by simp [MvPolynomial.map_map, e])

variable {l : Ultrafilter T} {G : T → Local A} {Λ : T → Type} [∀ t, Ring (Λ t)] [∀ t, RamanujanBound.BigLength (Λ t)] {Q : ∀ t, (G t).Value (Λ t)} {N : ∀ t, Submodule (Λ t) (Q t)}
  (V : Sight l Q N) {γ : Germs F R}

variable (l G) in
def stages : Ultrafilter (Σ t, (G t).I) := l.bind fun t => (G t).filter.map (Sigma.mk t)

theorem eventually_stages {p : (Σ t, (G t).I) → Prop} : (∀ᶠ x in stages l G, p x) ↔ ∀ᶠ t in l, ∀ᶠ i in (G t).filter, p ⟨t, i⟩ := .rfl

namespace Sight

theorem exists_action (B : Subalgebra A Qbar) [Module.Finite A B] (β : Type) [Fintype β] [DecidableEq β] (𝔣 : ∀ t, (G t).Frame) [∀ t, (G t).Has (𝔣 t)]
    {n : ∀ t, (G t).I → L → ℕ} (P : ∀ t, Legs (G t) (n t)) :
    ∃ 𝒜 : Action B (Matrix β β V.carrier) (stages l G) fun p => (β × (𝔣 p.1).w p.2) × ∀ l, Fin (n p.1 p.2 l),
      (∀ a (c : ∀ t, (G t).Coef), Commute (𝒜.act a) (scalar β (V.ψ (coef <| c ·)))) ∧
      (∀ s : L × B × ℝ, (𝒜.act fun _ => 1 ⊗ₖ Line.jet _ s) = scalar β (V.ψ fun t => (P t).jet (𝔣 t) (s.1, s.2.1, s.2.2))) ∧
      (∀ c : B, (𝒜.act fun _ => c • 1) = scalar β (V.ψ fun _ => algebraMap Qbar _ c)) ∧
      ∀ q : ∀ _, _, 𝒜.act (q · ⊗ₖ 1) = of fun b c => V.ψ fun t => parts (𝔣 t) (q ⟨t, ·⟩) b c := by
  let 𝒜 : Action B V.carrier (stages l G) fun p => (𝔣 p.1).w p.2 × (P p.1).frame.w p.2 :=
    ⟨V.ψ.comp (.pi fun t => (wideHom ((𝔣 t).mul (P t).frame) B).comp (.pi fun i =>
      Pi.evalRingHom (fun p : Σ t, (G t).I => Matrix ((𝔣 p.1).w p.2 × (P p.1).frame.w p.2) ((𝔣 p.1).w p.2 × (P p.1).frame.w p.2) B) ⟨t, i⟩)),
      fun h => V.congr ((eventually_stages.1 h).mono fun t k => wideHom_congr (𝔣 := (𝔣 t).mul (P t).frame) (B := B) k)⟩
  let ℬ : Action B (Matrix β β V.carrier) (stages l G) _ := ⟨⟨⟨⟨𝒜.blocks, 𝒜.blocks_one⟩, fun _ _ => 𝒜.blocks_mul⟩, ext fun _ _ => map_zero 𝒜.act,
    fun _ _ => ext fun _ _ => Eq.trans rfl (map_add 𝒜.act _ _)⟩, 𝒜.blocks_congr⟩
  obtain ⟨𝒞, comm, key⟩ : ∃ 𝒞 : Action B (Matrix β β V.carrier) (stages l G) fun p => (β × (𝔣 p.1).w p.2) × ∀ l, Fin (n p.1 p.2 l),
      (∀ a (x : ∀ t, (G t).Coef) b c, Commute (𝒞.act a b c) (V.ψ (coef <| x ·))) ∧ ∀ (q y : ∀ _, _) b c, 𝒞.act (fun p => q p ⊗ₖ y p) b c =
        V.ψ fun t => parts (𝔣 t) (q ⟨t, ·⟩) b c * op ((𝔣 t).shift (wideHom (P t).frame B fun i => reindex ((P t).equiv i) ((P t).equiv i) (y ⟨t, i⟩)).unop) := by
    let e (p : Σ t, (G t).I) := (Equiv.prodCongr (.refl (β × (𝔣 p.1).w p.2)) ((P p.1).equiv p.2)).trans (.prodAssoc ..)
    refine ⟨ℬ.comap fun p => (reindexRingEquiv B (e p)).toRingHom, fun a x b c => ?_, fun q y b c => ?_⟩
    · exact Commute.map (funext fun t => (commute_coef (𝔣 := (𝔣 t).mul (P t).frame) (fun i => (reindex (e _) (e _) (a ⟨t, i⟩)).submatrix (b, ·) (c, ·)) (x t)).eq) V.ψ
    · exact congrArg V.ψ (funext fun t => wideHom_kronecker (𝔣 := 𝔣 t) (𝔤 := (P t).frame) (fun i => (q ⟨t, i⟩).submatrix (b, ·) (c, ·))
        fun i => reindex ((P t).equiv i) ((P t).equiv i) (y ⟨t, i⟩))
  clear ℬ 𝒜
  have left (q : ∀ _, _) : 𝒞.act (q · ⊗ₖ 1) = of fun b c => V.ψ fun t => parts (𝔣 t) (q ⟨t, ·⟩) b c := by ext; simp [key, ← Pi.one_def]
  have one (t) (x : B) (b c : β) : parts (𝔣 t) (fun _ => x • 1) b c = algebraMap Qbar _ (if b = c then x else 0 : B) :=
    Eq.trans (congrArg (wideHom _ B) (by ext; split_ifs <;> simp [one_apply, *])) (wideHom_scalar _)
  refine ⟨𝒞, fun a x => ext fun b c => by simpa using (comm a x b c).eq, fun s => ext fun b c => ?_, fun x => ?_, left⟩
  · have := (one · 1 b c)
    simp only [one_smul] at this
    by_cases e : b = c <;> simp only [key, this] <;> simp [e, ← Pi.zero_def]
    simp only [Legs.jet, ← show _ = Line.jet _ (s.1, s.2.1.1, s.2.2) from jet_map' B.val.toRingHom _ s]; rfl
  · refine Eq.trans (by simp [smul_kronecker]) ((left fun _ => x • 1).trans (ext fun b c => ?_))
    by_cases e : b = c <;> simp only [of_apply, one] <;> simp [e, ← Pi.zero_def]

end Sight

variable (A) in
def GoodOver (X : Factor) : Prop := ∀ (𝒪 K : Type) [CommRing 𝒪] [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [CharZero K] [Algebra A 𝒪], Good 𝒪 K X

variable {V} {φ : E →+* V.carrier} {ε : E →ₐ[Qbar] F} {u : Bool → ∀ t, (G t).I → ℕ} {σ : Bool → T → Qbar →+* Qbar} [∀ t, FinLen (Λ t) (N t)]

set_option maxHeartbeats 600000 in
theorem Sight.Generic.tendsto_codim (h : V.Generic γ φ ε u σ) (steady : Steady) (good : ∀ k, GoodOver A (S.factor k)) (side : S.ι → Bool) (pos : ∀ k, 0 < a k)
    {𝔣 : ∀ t, (G t).Frame} [∀ t, (G t).Has (𝔣 t)] {ρ : ℝ} (hρ : 0 < ρ) (size : ∀ t i, card ((𝔣 t).w i) = ρ * S.vol fun k => S.units (u (side k) t i) k)
    {M : ∀ t, (G t).Value (Λ t)} {top : ∀ t, Submodule (Λ t) (M t)} {mark : ∀ t, J → Submodule (Λ t) (M t)} {g : ∀ t, (G t).I → S.ι → ℤ} {I : ∀ t, (G t).I → ∀ k, J → _}
    (hg : ∀ t i k, g t i k = ⌈a k * S.units (u (side k) t i : ℝ) k⌉) (hI : ∀ t i k j, I t i k j =
      (exps (m j k) fun x => ⌈((m j k).get x).2 * S.units (u (side k) t i : ℝ) k⌉₊).map (MvPolynomial.map (if S.moving k then σ (side k) t else .id _)))
    (cover : ∀ (B : Subalgebra A Qbar) [Module.Finite A B], ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β), ∀ t,
      (∀ i k, ∃ (c : ℕ) (q : J → Matrix (Fin c) _ B), Presents B.val.toRingHom (degrees _ (g t i k)) (I t i k) q) → Covers β B (𝔣 t) (g t) (I t) (Q t) (M t) (N t) ⊥ (top t) (mark t))
    {f : J → α → E} {f' : ∀ t, J → α → (G t).Coef} (hf : ∀ j, V.Lifts φ (f' · j) (f j)) :
    Tendsto (fun t => ρ * ((card α * rlen (Λ t) (top t) - rlen (Λ t) ((M t).sol (mark t) (.range fun j => (j, f' t j)) (top t))) / rlen (Λ t) (N t))) l
      (𝓝 (card α * γ.dim (∅ : Problem S F Unit) a - γ.dim (.range fun j => (m j, (ε <| f j ·))) a)) := by
  obtain ⟨𝒪, K, _, _, _, _, _, _, _, _, _, _, defined⟩ := exists_ring A m
  let τ (t k) := if S.moving k then σ (side k) t else .id _
  obtain ⟨_, same⟩ := l.eventually_exists_iff.1 (.of_forall fun t => exists_eq' (a' := fun k => (τ t k).comp (algebraMap K Qbar)))
  obtain ⟨t₀, rfl⟩ := same.exists
  obtain ⟨B, _, mem⟩ := exists_order A fun k : Option S.ι => (k.elim (.id _) (τ t₀)).comp (toBar 𝒪 K)
  let e (k) : 𝒪 →+* B := RingHom.codRestrict _ B (mem k)
  obtain ⟨β, _, _, cover⟩ := cover B
  have := Classical.decEq β
  have big (k) : Tendsto (fun p : Σ t, (G t).I => (u (side k) p.1 p.2 : ℝ)) (stages l G) atTop :=
    tendsto_natCast_atTop_iff.2 fun _ m => eventually_stages.2 (.of_forall fun t => h.big _ t m)
  let C := Course.real m a (fun k => σ (side k) t₀) _ (fun _ _ => by positivity) big
  obtain ⟨q, hq⟩ : ∃ q : ∀ t i, J → Matrix (β × (𝔣 t).w i) _ B, ∀ᶠ t in l, (∀ i, Like B.val.toRingHom (C.g · ⟨t, i⟩) (C.ideals ⟨t, i⟩) (q t i)) ∧
      card α * rlen (Λ t) (top t) - rlen (Λ t) ((M t).sol (mark t) (.range fun j => (j, f' t j)) (top t)) =
        rankOn (Q t) (N t) (.of fun (p : α × β) (c : J × β) => parts (𝔣 t) (q t · c.1) p.2 c.2 * coef (f' t c.1 p.1)) := by
    refine (skolem (P := fun t (q : ∀ i, J → Matrix (β × (𝔣 t).w i) _ B) => (∀ i, Like B.val.toRingHom (C.g · ⟨t, i⟩) (C.ideals ⟨t, i⟩) (q i)) ∧ _ =
      rankOn (Q t) (N t) (.of fun (p : α × β) (c : J × β) => parts (𝔣 t) (q · c.1) p.2 c.2 * coef (f' t c.1 p.1)))).1 (same.mono fun t same => ?_)
    specialize cover t
    rw [show g t = fun i k => C.g k ⟨t, i⟩ from funext₂ (hg t),
      show I t = (C.ideals ⟨t, ·⟩) from funext₃ fun i k j => (hI ..).trans ((defined j k).map_eq (congrFun same k) _)] at cover
    refine (cover fun i k => ?_).rank (f' t)
    choose P _ eq using (defined · k)
    exact (exists_presents_self 𝒪 _ (finite_degrees _)).imp fun _ ⟨_, h⟩ => ⟨_, (h.exps (n := (C.n k · ⟨t, i⟩)) eq).map (e k) (τ t₀ k) rfl⟩
  clear cover hI hg
  refine Tendsto.congr' (hq.mono fun t h => congrArg (fun x => ρ * (x / _)) h.2.symm) (((V.tendsto _).const_mul ρ).trans_eq (congrArg _ (eq_of_forall_dist_le fun δ hδ => ?_)))
  obtain ⟨W, est⟩ := exists_estimate (m := m) (fun k _ => good k 𝒪 K) defined (fun k _ => pos k) (half_pos hδ)
  obtain ⟨U, x⟩ := reads_one (m := m) γ W.b_pos (fun k _ => pos k) (ε <| f · ·)
  obtain ⟨x, plain⟩ := x.restrict (𝒪 := 𝒪) (K := K) W.b_pos steady
  obtain ⟨P, lines⟩ := h.lines (fun s : Leg S => side s.1) 𝔣 W.b_pos W.b_nat
  obtain ⟨𝒜, comm, jet, smul, left⟩ := V.exists_action B β 𝔣 P
  have equal {α' β' : Type} [Fintype α'] [Fintype β'] (X : Matrix α' β' (Leg S × 𝒪 × ℝ ⊕ E)) :
      mrank (X.map (Sum.elim (fun s => 𝒜.act fun _ => 1 ⊗ₖ Line.jet _ (s.1, e s.1.1 s.2.1, s.2.2)) ((scalar β).comp φ))) =
        mrank (X.map (Sum.elim (fun s => U.x (s.1, toBar 𝒪 K s.2.1, s.2.2)) (U.φ.comp ((γ.emb : F →+* GaussianFoundations.Laurent.UltraPower R γ.filter).comp ε)))) := by
    have := lines (X.map (Sum.map (fun s => (s.1, toBar 𝒪 K s.2.1, s.2.2)) id)) fun p q s => by
      rw [map_apply]; rcases X p q with s | _ <;> rintro ⟨⟩; exact (Algebra.IsIntegral.isIntegral (R := A) (e none s.2.1)).map B.val
    rw [← congrArg (γ.lineRank · _) (one_mul W.b), ← U.lineRank, ← mrank_map _ (scalar (α := V.carrier) β)] at this
    convert this using 2 <;> refine ext fun p q => ?_ <;> simp only [map_apply] <;> rcases X p q with s | _ <;> try rfl
    refine (jet _).trans (congrArg _ (V.congr (same.mono fun t h => congrArg (fun x => (P t).jet _ (_, x, _)) ?_)))
    exact congr($h s.1.1 (algebraMap 𝒪 K s.2.1)).symm.trans (by simp [τ, s.1.1.2])
  have y := est (C := C) (f := fun j p => scalar β (V.ψ (coef <| f' · j p))) (c := (scalar β <| φ <| algebraMap Qbar E <| toBar 𝒪 K ·)) <|
    .mk (ι := B.val.toRingHom) (e <| some ·) (e none) (fun _ => rfl) (fun k h => by ext; simp [e, τ, h]) (q := fun p => q p.1 p.2)
      (eventually_stages.2 (hq.mono fun _ h => .of_forall h.1)) (ρ := card β * ρ) (by positivity)
      (tendsto_const_nhds.congr' ((eventually_all.2 fun k => (big k).eventually_gt_atTop 0).mono fun p h => (eq_div_iff (S.vol_pos fun k => S.units_pos (h k) k).ne').2 (by
        rw [Fintype.card_prod, Nat.cast_mul, size, mul_assoc]))) (w := fun k p => ⌈W.b * u (side k) p.1 p.2⌉₊)
      (fun k => (Tendsto.comp (Rate.ceil W.b_pos.le) (big k)).congr (by simp [C, Blocks.units, k.2])) 𝒜 (fun _ _ _ => comm ..) (fun _ => rfl)
      (fun c => by rw [smul, h.scalars]; rfl) (fun k _ _ _ _ X => ((plain k X).comp (tendsto_nat_ceil_atTop.comp ((big k).const_mul_atTop W.b_pos))).trans_eq (by
        convert congrArg 𝓝 (equal (X.map (Sum.map (fun s => (⟨k, s.1⟩, s.2)) Int.cast))).symm using 3 <;> rw [subst, Matrix.map_map] <;> congr 1 <;>
          funext s <;> cases s <;> simp [-scalar_apply])) rfl
  rw [W.value_unit (f := (scalar β <| φ <| f · ·)) _ _ fun j => (hf j).elim fun z h => ⟨z.map (scalar (α := V.carrier) β).toMonoidHom, fun _ => by obtain ⟨c, e⟩ := h.1; change Commute _ (scalar β z.1); rw [← e]; exact comm .., 
    fun p => by rw [h.2, map_mul]; rfl⟩, mrank_comp, mul_comm (card β : ℝ), mul_assoc, mul_div_cancel₀ _ (by positivity)] at y
  refine (dist_triangle_right _ _ _).trans ((add_le_add (y.trans_eq' ?_) (est x)).trans (add_halves δ).le)
  refine congrArg₂ (fun x y => |ρ * mrank x - y|) (ext fun p c => ?_) ((W.value_congr equal (algebraMap Qbar E <| toBar 𝒪 K ·) f).trans (by simp))
  rw [comp_apply, of_apply, left, scalar_apply, mul_diagonal]; exact (map_mul V.ψ ..).symm

end GaussianVarieties.Transfer
