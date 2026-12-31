import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Defs
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.TameInertia
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Deligne
import Gln.Reciprocity.FontaineMazur.Character.Constituents

open NumberField Matrix Module Filter Topology

namespace FontaineMazurTheory.Local.Monodromy

open Character Character.Linear

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  {bad : Finset ℕ} {w q : ℕ} {𝔔 : Ideal (𝓞 Ω)} {α : PadicAlgCl ℓ} {n : Type} [Fintype n] [DecidableEq n]

def IsSmall (a : ℝ) (α : PadicAlgCl ℓ) : Prop := IsIntegral ℤ α ∧ ∀ e : PadicAlgCl ℓ →+* ℂ, ‖e α‖ ^ 2 ≤ a

theorem isSmall_pow {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : m ≠ 0) : IsSmall (a ^ m) (α ^ m) ↔ IsSmall a α :=
  and_congr (IsIntegral.pow_iff hm.bot_lt) <| forall_congr' fun e => by
    rw [map_pow, norm_pow, pow_right_comm, pow_le_pow_iff_left₀ (by positivity) ha hm]

variable (ℓ q 𝔔) in
structure Setting : Prop where
  bound : EigenvalueBound Ω ℓ
  prime : q.Prime
  ne : q ≠ ℓ
  max : 𝔔.IsMaximal
  mem : (q : 𝓞 Ω) ∈ 𝔔

theorem continuous_of_trace {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ρ : G →* Matrix n n (PadicAlgCl ℓ)} (span : Submodule.span (PadicAlgCl ℓ) (Set.range ρ) = ⊤)
    (h : Continuous fun g => (ρ g).trace) : Continuous ρ := by
  have all (X) (hX : X ∈ Submodule.span (PadicAlgCl ℓ) (Set.range ρ)) : Continuous fun g => (X * ρ g).trace := by
    induction hX using Submodule.span_induction with
    | mem _ hX => obtain ⟨a, rfl⟩ := hX; simp only [← map_mul]; exact h.comp (by fun_prop)
    | zero => simpa using continuous_const
    | add _ _ _ _ a b => simp only [add_mul, trace_add]; exact a.add b
    | smul c _ _ a => simp only [Matrix.smul_mul, trace_smul]; exact a.const_smul c
  exact continuous_matrix fun i j => by simpa [trace_single_mul] using all (single j i 1) (span ▸ trivial)

theorem inducedMatrix_mulVec {k G ι : Type} [Field k] [Group G] [Fintype ι] [DecidableEq ι] {U : Subgroup G} {x : ι → G}
    (ρ : U →* Matrix n n k) (hx : IsTransversal U ⊤ x) {F : G → n → k} (hF : ∀ (u : U) g, F (u * g) = ρ u *ᵥ F g) (g : G) :
    inducedMatrix ρ hx ⟨g, trivial⟩ *ᵥ (fun p => F (x p.1)⁻¹ p.2) = fun p => F ((x p.1)⁻¹ * g) p.2 := by
  ext ⟨i, a⟩
  refine (Fintype.sum_prod_type _).trans ?_
  change ∑ j, (extend ρ ((x i)⁻¹ * g * x j) *ᵥ F (x j)⁻¹) a = _
  obtain ⟨j, hj, only⟩ := hx.existsUnique (g⁻¹ * x i) trivial
  rw [Fintype.sum_eq_single j fun l ne => ?_, extend_of_mem ρ (by simpa using inv_mem hj), ← hF]
  · simp
  · rw [extend_of_notMem ρ fun mem => ne (only l (by simpa using inv_mem mem))]; simp

namespace Setting

variable (h : Setting ℓ q 𝔔)
include h

theorem of_representation {V : Type} [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [FiniteDimensional (PadicAlgCl ℓ) V]
    (ρ : Representation (PadicAlgCl ℓ) Gal(Ω/ℚ) V) (ar : IsArithmetic bad ⊤ w ρ.character) {φ : Gal(Ω/ℚ)}
    (hφ : Raises 𝔔 φ⁻¹ q) {v : V} (ne : v ≠ 0) (fixed : ∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), ρ ι v = v) (eq : ρ φ v = α • v) :
    IsSmall (q ^ w) α := by
  induction hd : finrank (PadicAlgCl ℓ) V using Nat.strong_induction_on generalizing V with | _ d ih
  subst hd
  by_cases simple : IsSimple ρ
  · have := nontrivial_of_ne _ _ ne
    have b := finBasis (PadicAlgCl ℓ) V
    let R : Gal(Ω/ℚ) →* Matrix _ _ _ := (MonoidHomClass.toMonoidHom (LinearMap.toMatrixAlgEquiv b)).comp ρ
    have span : Submodule.span (PadicAlgCl ℓ) (Set.range R) = ⊤ := 
      span_range_comp (ρ := ρ) simple.span_eq_top (LinearMap.toMatrixAlgEquiv b)
    rw [show ρ.character = fun g => (R g).trace from funext fun g => LinearMap.trace_eq_matrix_trace _ b _] at ar
    have acts g : R g *ᵥ b.equivFun v = b.equivFun (ρ g v) := LinearMap.toMatrix_mulVec_repr b b _ v
    exact h.bound R (continuous_of_trace span ar.continuous) span ar h.prime h.ne h.max h.mem hφ
      (b.equivFun.map_ne_zero_iff.2 ne) (fun ι hι => by rw [acts, fixed ι hι]) (by rw [acts, eq, map_smul])
  simp only [IsSimple, not_forall, not_or] at simple
  obtain ⟨W, stable, bot, top⟩ := simple
  have add : ρ.character = (ρ.subrepresentation W stable).character + (ρ.quotient W stable).character :=
    funext (character_eq_add ρ W stable)
  have sub : IsTrace ⊤ (ρ.subrepresentation W stable).character :=
    isTrace_of_representation ((ρ.subrepresentation W stable).comp (Subgroup.subtype ⊤)) (by simp) fun _ => rfl
  have quot : IsTrace ⊤ (ρ.quotient W stable).character :=
    isTrace_of_representation ((ρ.quotient W stable).comp (Subgroup.subtype ⊤)) (by simp) fun _ => rfl
  by_cases mem : v ∈ W
  · exact ih _ (Submodule.finrank_lt top) (ρ.subrepresentation W stable) (ar.of_isSummand ⟨sub, by simpa [add] using quot⟩)
      (v := ⟨v, mem⟩) (by simpa) (fun ι hι => Subtype.ext (fixed ι hι)) (Subtype.ext eq) rfl
  · refine ih _ ?_ (ρ.quotient W stable) (ar.of_isSummand ⟨quot, by simpa [add] using sub⟩)
      (v := W.mkQ v) (by simpa) (fun ι hι => congrArg W.mkQ (fixed ι hι)) (congrArg W.mkQ eq) rfl
    have := W.finrank_quotient_add_finrank
    have := mt Submodule.finrank_eq_zero.1 bot
    omega

theorem of_degree {V : Type} [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [FiniteDimensional (PadicAlgCl ℓ) V]
    (ρ : Representation (PadicAlgCl ℓ) Gal(Ω/ℚ) V) (ar : IsArithmetic bad ⊤ w ρ.character) {ψ : Gal(Ω/ℚ)} {m : ℕ}
    (hm : m ≠ 0) (hψ : Raises 𝔔 ψ⁻¹ (q ^ m)) {v : V} (ne : v ≠ 0) (fixed : ∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), ρ ι v = v)
    (eq : ρ ψ v = α • v) : IsSmall ((q ^ w) ^ m) α := by
  have := h.max
  obtain ⟨φ, hφ : Raises 𝔔 φ⁻¹ q⟩ := Primes.exists_inv_smul_sub_pow_mem h.prime 𝔔 h.mem
  have mul a b y : ρ a (ρ b y) = ρ (a * b) y := by simp
  obtain ⟨W, hW⟩ : ∃ W : Submodule (PadicAlgCl ℓ) V, ∀ y, y ∈ W ↔ (∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), ρ ι y = y) ∧ ρ (φ ^ m) y = α • y :=
    ⟨(⨅ ι ∈ 𝔔.inertia Gal(Ω/ℚ), End.eigenspace (ρ ι) 1) ⊓ End.eigenspace (ρ (φ ^ m)) α, by
      simp only [Submodule.mem_inf, Submodule.mem_iInf, End.mem_eigenspace_iff, one_smul, implies_true]⟩
  have stable (y) (hy : y ∈ W) : ρ φ y ∈ W := by
    rw [hW] at hy ⊢
    refine ⟨fun ι hι => ?_, by rw [mul, ← pow_succ, pow_succ', ← mul, hy.2, map_smul]⟩
    simpa using congrArg (ρ φ) (hy.1 _ (hφ.conj_mem hι))
  have mem : v ∈ W := (hW v).2 ⟨fixed, by simpa [eq] using congrArg (ρ ψ) (fixed _ (hψ.mul_inv_mem (hφ.pow m)))⟩
  obtain ⟨β, y, hy, ne, eq⟩ := exists_eigenvector (W.ne_bot_iff.2 ⟨v, mem, ne⟩) stable
  obtain ⟨fixed, power⟩ := (hW y).1 hy
  rw [map_pow, End.HasEigenvector.pow_apply ⟨End.mem_eigenspace_iff.2 eq, ne⟩] at power
  rw [← smul_left_injective _ ne power, isSmall_pow (by positivity) hm]
  exact h.of_representation ρ ar hφ ne fixed eq

theorem of_normal {U : Subgroup Gal(Ω/ℚ)} [U.Normal] (ρ : U →* Matrix n n (PadicAlgCl ℓ)) {τ}
    (ar : IsArithmetic bad U w τ) (trace : ∀ u : U, τ u = (ρ u).trace) {ψ : U} {m : ℕ} (hm : m ≠ 0)
    (hψ : Raises 𝔔 ψ.1⁻¹ (q ^ m)) {v : n → PadicAlgCl ℓ} (ne : v ≠ 0)
    (fixed : ∀ u : U, u.1 ∈ 𝔔.inertia Gal(Ω/ℚ) → ρ u *ᵥ v = v) (eq : ρ ψ *ᵥ v = α • v) : IsSmall ((q ^ w) ^ m) α := by
  have := ar.finiteIndex
  let I := 𝔔.inertia Gal(Ω/ℚ)
  obtain ⟨F, hF, zero⟩ : ∃ F : Gal(Ω/ℚ) → n → PadicAlgCl ℓ, (∀ (u : U) (ι : I), F (u * ι) = ρ u *ᵥ v) ∧ ∀ g ∉ U ⊔ I, F g = 0 := by
    have through : Function.FactorsThrough (fun p : U × I => ρ p.1 *ᵥ v) fun p => (p.1 * p.2 : Gal(Ω/ℚ)) := fun a b same => by
      have : (b.1⁻¹ * a.1).1 = (b.2 * a.2⁻¹).1 := by
        simpa [mul_assoc] using congrArg (b.1.1⁻¹ * · * a.2.1⁻¹) same
      refine Eq.trans ?_ (congrArg (ρ b.1 *ᵥ ·) (fixed _ (this ▸ (b.2 * a.2⁻¹).2)))
      rw [mulVec_mulVec, ← map_mul]
      exact congrArg (ρ · *ᵥ v) (mul_inv_cancel_left b.1 a.1).symm
    exact ⟨_, fun u ι => through.extend_apply 0 (u, ι), fun g out =>
      Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => out (hp ▸ Subgroup.mul_mem_sup p.1.2 p.2.2)⟩
  have laws g : (∀ u : U, F (u * g) = ρ u *ᵥ F g) ∧ (∀ ι ∈ I, F (g * ι) = F g) ∧ F (g * ψ) = α • F g := by
    by_cases mem : g ∈ U ⊔ I
    · obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 mem
      lift a to U using ha
      lift b to I using hb
      rw [hF]
      refine ⟨fun u => by simpa [mul_assoc] using hF (u * a) b, fun ι hι => by simpa [mul_assoc] using hF a (b * ⟨ι, hι⟩), ?_⟩
      simpa [mul_assoc, ← mulVec_mulVec, eq, mulVec_smul] using hF (a * ψ) ⟨_, hψ.conj_mem b.2⟩
    · simp only [zero g mem, mulVec_zero, smul_zero]
      exact ⟨fun u => zero _ (mt (mul_mem_cancel_left (Subgroup.mem_sup_left u.2)).1 mem),
        fun ι hι => zero _ (mt (mul_mem_cancel_right (Subgroup.mem_sup_right hι)).1 mem),
        zero _ (mt (mul_mem_cancel_right (Subgroup.mem_sup_left ψ.2)).1 mem)⟩
  obtain ⟨d, x, hx⟩ := exists_isTransversal (T := U) le_top
  let R : Representation (PadicAlgCl ℓ) Gal(Ω/ℚ) (Fin d × n → PadicAlgCl ℓ) :=
    (MonoidHomClass.toMonoidHom toLinAlgEquiv').comp ((inducedMatrix ρ hx).comp Subgroup.topEquiv.symm.toMonoidHom)
  have acts g : R g (fun p => F (x p.1)⁻¹ p.2) = _ := inducedMatrix_mulVec ρ hx (fun u g => (laws g).1 u) g
  have char : R.character = ind U τ := funext fun g => by
    have ext g : τ g = (extend ρ g).trace := by
      by_cases mem : g ∈ U
      · rw [extend_of_mem ρ mem, ← trace]
      · rw [extend_of_notMem ρ mem, ar.isTrace.zero g mem, trace_zero]
    simp only [hx.ind_eq ar.isTrace.conj, ext]
    exact (trace_toLin'_eq _).trans (trace_inducedMatrix ρ hx ⟨g, trivial⟩)
  refine h.of_degree (bad := bad) R (char ▸ ar.induce) hm hψ (v := fun p => F (x p.1)⁻¹ p.2) (fun vanish => ne (funext fun a => ?_))
    (fun ι hι => by simp only [acts, (laws _).2.1 ι hι]) (by simp only [acts, (laws _).2.2]; rfl)
  obtain ⟨i, -⟩ := hx.existsUnique 1 trivial
  simpa [vanish, show F 1 = v by simpa using hF 1 1] using (congrFun (acts (x i)) (i, a)).symm

end Setting

variable {A : Type} [Group A] [TopologicalSpace A] {i : A →* Gal(Ω/ℚ)} {ρ : A →* Matrix n n (PadicAlgCl ℓ)}

def IsArithmeticRep (i : A →* Gal(Ω/ℚ)) (w : ℕ) (ρ : A →* Matrix n n (PadicAlgCl ℓ)) : Prop :=
  ∃ bad τ, IsArithmetic bad i.range w τ ∧ ∀ a, τ (i a) = (ρ a).trace

theorem Setting.isSmall (h : Setting ℓ q 𝔔) (hi : IsOpenEmbedding i) (ar : IsArithmeticRep i w ρ) {σ : A} {f : ℕ}
    (hf : f ≠ 0) (hσ : Raises 𝔔 (i σ) (q ^ f)) {v : n → PadicAlgCl ℓ} (ne : v ≠ 0)
    (fixed : ∀ᶠ a in 𝓝 1, i a ∈ 𝔔.inertia Gal(Ω/ℚ) → ρ a *ᵥ v = v) (eq : ρ σ⁻¹ *ᵥ v = α • v) :
    IsSmall ((q ^ f : ℕ) ^ w) α := by
  obtain ⟨bad, τ, ar, trace⟩ := ar
  obtain ⟨s, sub, isOpen, one⟩ := mem_nhds_iff.1 fixed
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hi.isOpenMap s isOpen) ⟨1, one, map_one i⟩
  choose j mem hj using fun u : U.toSubgroup => hU u.2
  obtain ⟨bad', inertia, le⟩ := ((eventually_inertiaOutside_le U.isOpen).and (eventually_ge_atTop bad)).exists
  have index := (finiteIndex_of_isOpen_galois U.isOpen).index_ne_zero
  have power (m : ℕ) : ρ (σ⁻¹ ^ m) *ᵥ v = α ^ m • v := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, map_mul, ← mulVec_mulVec, eq, mulVec_smul, ih, smul_smul, pow_succ']
  rw [← isSmall_pow (by positivity) index, Nat.cast_pow, pow_right_comm _ f, ← pow_mul]
  refine h.of_normal (ρ.comp (.mk' j fun a b => hi.injective (by simp [hj])))
    ((ar.mono le).restrict (fun u hu => ⟨_, hj ⟨u, hu⟩⟩) U.isOpen inertia) (fun u => ?_)
    (ψ := ⟨_, U.toSubgroup.pow_index_mem (i σ⁻¹)⟩) (mul_ne_zero hf index) (by simpa [pow_mul] using hσ.pow U.toSubgroup.index) ne
    (fun u hu => sub (mem u) (show i (j u) ∈ _ by rwa [hj])) ?_
  · exact (Set.indicator_of_mem u.2 τ).trans (hj u ▸ trace (j u))
  · rw [← power]
    exact congrArg (ρ · *ᵥ v) (hi.injective (by simp [hj]))

end FontaineMazurTheory.Local.Monodromy
