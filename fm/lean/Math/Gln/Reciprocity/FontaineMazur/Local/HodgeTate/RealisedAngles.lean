import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Angles
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Irreducible.Main
import Gln.Reciprocity.FontaineMazur.Local.Towers.JointCharacters
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Archimedean.FrobeniusDense

noncomputable section

open MeasureTheory Filter Topology FontaineMazurTheory.Character FontaineMazurTheory.Local.Infinity

namespace FontaineMazurTheory.Local.Hodge

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ w r : ℕ} [Fact ℓ.Prime] {H : Subgroup Gal(Ω/ℚ)}
  {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {Θ : Multiset ℤ}

structure IsRelation (R : ℕ → (Gal(Ω/ℚ) → PadicAlgCl ℓ) → Multiset ℤ → Prop) : Prop where
  unique : ∀ {w τ Θ Θ'}, R w τ Θ → R w τ Θ' → Θ = Θ'
  zero : ∀ w, R w 0 0
  add : ∀ {w τ τ' Θ Θ'}, R w τ Θ → R w τ' Θ' → R w (τ + τ') (Θ + Θ')
  mul : ∀ {w w' τ c Θ θ}, R w τ Θ → R w' c {θ} → R (w + w') (τ * c) (Θ.map (· + θ))
  res : ∀ {w τ Θ} {S : Subgroup Gal(Ω/ℚ)}, IsOpen (S : Set Gal(Ω/ℚ)) → R w τ Θ → R w (res S τ) Θ
  tate : ∀ {χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ}, IsTate χ → R 2 χ {0}

omit [IsGalois ℚ Ω] in
theorem IsRelation.eventually {α : Type} {R : α → ℕ → (Gal(Ω/ℚ) → PadicAlgCl ℓ) → _} (h : ∀ s, IsRelation (R s)) (l : Filter α) [l.NeBot] :
    IsRelation fun w τ Θ => ∀ᶠ s in l, R s w τ Θ where
  unique a b := (a.and b).exists.elim fun s k => (h s).unique k.1 k.2
  zero w := .of_forall fun s => (h s).zero w
  add a b := b.mp (a.mono fun s => (h s).add)
  mul a b := b.mp (a.mono fun s => (h s).mul)
  res o a := a.mono fun s => (h s).res o
  tate t := .of_forall fun s => (h s).tate t

def anglesOf (w : ℕ) (a : Fin r → ℕ) : Multiset ℤ := Finset.univ.val.map fun i => 2 * a i - w

theorem IsRelation.exists_isAngles [IsAlgClosed Ω] {R : ℕ → (Gal(Ω/ℚ) → PadicAlgCl ℓ) → _} (h : IsRelation R)
    (total : ∀ {H w τ} {r : ℕ}, Arith H w τ → IsIrreducibleTrace H τ → τ 1 = r → ∃ a : Fin r → Fin (w + 1), R w τ (anglesOf w (a ·)))
    (ext : ∀ {w τ Θ} k, Arith ⊤ w τ → R w τ Θ → R (k * w) (exterior k τ) ((Θ.powersetCard k).map Multiset.sum)) :
    ∃ Θ, IsAngles Θ ∧ ∀ {H w τ}, Arith H w τ → R w τ (Θ τ) := by
  let P (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (Θ : Multiset ℤ) := R w τ Θ ∧ τ 1 = Θ.card ∧ ∀ k ∈ Θ, ∃ a b : ℕ, a + b = w ∧ k = a - b
  have ex {H w τ} (a : Arith H w τ) : ∃ Θ, P w τ Θ := by
    have := a.finiteIndex
    obtain ⟨n, t, ht, e⟩ := a.isTrace.exists_eq_sum
    rw [e]
    refine Finset.sum_induction _ (∃ Θ, P w · Θ) (fun _ _ ⟨_, x⟩ ⟨_, y⟩ => ⟨_, h.add x.1 y.1, by simp [x.2.1, y.2.1],
      fun k m => (Multiset.mem_add.1 m).elim (x.2.2 k) (y.2.2 k)⟩) ⟨0, h.zero w, by simp⟩ fun i _ => ?_
    obtain ⟨r, -, rank, -⟩ := (ht i).1.exists_rank
    obtain ⟨b, has⟩ := total (a.of_isSummand (ht i).2) (ht i).1 rank
    exact ⟨_, has, by simp [anglesOf, rank], Multiset.forall_mem_map_iff.2 fun i _ => ⟨b i, w - b i, by beta_reduce; omega⟩⟩
  have all τ : ∃ Θ, ∀ {H w}, Arith H w τ → P w τ Θ := by
    by_cases zero : τ 1 = 0
    · refine ⟨0, fun a => (ex a).elim fun Θ p => ?_⟩
      obtain rfl : Θ = 0 := by simpa [zero] using p.2.1.symm
      exact p
    by_cases! some : ∃ H w, Arith H w τ
    · obtain ⟨H, w, a⟩ := some
      exact (ex a).imp fun Θ p _ _ b => 
        Characters.weight_eq (a.choose_spec.mono Finset.subset_union_left) (b.choose_spec.mono Finset.subset_union_right) zero ▸ p
    · exact ⟨0, fun a => (some _ _ a).elim⟩
  choose Θ p using all
  exact ⟨Θ, ⟨fun a => (p _ a).2.1, fun a => (p _ a).2.2, fun a b => h.unique (p _ (a.add b)).1 (h.add (p _ a).1 (p _ b).1),
    fun a b e => h.unique (p _ (a.mul b)).1 (h.mul (p _ a).1 (e ▸ (p _ b).1)), fun a le o => h.unique (p _ (a.res le o)).1 (h.res o (p _ a).1),
    fun t => h.unique (p _ ⟨_, t.isArithmetic⟩).1 (h.tate t),
    fun k a => h.unique (p _ (a.imp fun _ x => isArithmetic_exterior x k)).1 (ext k a (p _ a).1)⟩, fun a => (p _ a).1⟩

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} (T : Tower K Ω G) (σ : PadicAlgCl ℓ →+* ℂ)



def angleTrace (Θ : Multiset ℤ) (z : ℂˣ) : ℂ := (Θ.map fun k => ((z : ℂ) / ‖(z : ℂ)‖) ^ k).sum

theorem angleTrace_eq (Θ : Multiset ℤ) : angleTrace Θ = parameterTrace (Θ.map (·, 0)) := funext fun z => by
  simp [angleTrace, parameterTrace, unitaryChar]

def Reads (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (f : K → ℂ) : Prop := Continuous f ∧
  ∀ v, (T.prime v).Prime → T.prime v ∉ T.bad → f (T.sheet v) = σ (τ (T.gal (T.sheet v))) / (√(T.prime v) : ℝ) ^ w

def HasAngles (h : ℂˣ →* Pt K) (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (Θ : Multiset ℤ) : Prop :=
  ∃ f, Reads T σ w τ f ∧ ∀ z, f (h z).sheet = angleTrace Θ z

variable {T σ} {h : ℂˣ →* Pt K} {U : K → Matrix (Fin r) (Fin r) ℂ}

theorem Reads.unique {f f'} (a : Reads T σ w τ f) (b : Reads T σ w τ f') : f = f' :=
  funext (Parameters.Arch.mem_of_sheets T (bad := T.bad) (isClosed_eq a.1 b.1) fun v p g => (a.2 v p g).trans (b.2 v p g).symm)

theorem reads_trace (u : T.Realises σ H w τ U) : Reads T σ w τ fun k => (U k).trace := by
  obtain ⟨C, le⟩ := u.lipschitz
  refine ⟨.matrix_trace <| continuous_matrix fun i j => continuous_iff_continuousAt.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ => norm_nonneg _) (le · b i j) (Continuous.tendsto' (by fun_prop) _ _ (by simp)), fun v p g => ?_⟩
  simpa using u.trace_eq v p g 1 1

theorem hasAngles_of_exponents (u : T.Realises σ H w τ U) {a} (e : HasExponents w (fun z => U (h z).sheet) a) : HasAngles T σ h w τ (anglesOf w a) :=
  ⟨_, reads_trace u, fun z => by rw [angleTrace_eq, anglesOf, Multiset.map_map]; exact e.trace_eq z⟩

theorem isRelation_hasAngles (ell : ℓ ∈ T.bad) (one : ∀ z, T.gal (h z).sheet = 1) : IsRelation (HasAngles T σ h) where
  unique := fun ⟨f, a, e⟩ ⟨f', b, e'⟩ => Multiset.map_injective (Prod.mk_left_injective 0) <| Member.parameterTrace_injective <| funext fun z => by
    rw [← angleTrace_eq, ← angleTrace_eq, ← e, ← e', a.unique b]
  zero _ := ⟨0, ⟨continuous_const, by simp⟩, by simp [angleTrace]⟩
  add := fun ⟨f, a, e⟩ ⟨f', b, e'⟩ => ⟨f + f', ⟨a.1.add b.1, fun v p g => by simp [a.2 v p g, b.2 v p g, add_div]⟩, by simp [e, e', angleTrace]⟩
  mul := fun ⟨f, a, e⟩ ⟨f', b, e'⟩ => ⟨f * f', ⟨a.1.mul b.1, fun v p g => by simp [a.2 v p g, b.2 v p g, pow_add, div_mul_div_comm]⟩,
    fun z => by simp [e, e', angleTrace, zpow_add₀, Multiset.sum_map_mul_right]⟩
  res {_ _ _ S} o := fun ⟨f, a, e⟩ => ⟨(T.gal ⁻¹' S).indicator f,
    ⟨(IsClopen.preimage ⟨S.isClosed_of_isOpen o, o⟩ T.continuous_gal).continuous_indicator a.1,
      fun v p g => by by_cases m : T.gal (T.sheet v) ∈ S <;> simp [res, m, a.2 v p g]⟩, by simp [one, e]⟩
  tate t := ⟨1, ⟨continuous_const, fun v p g => by
    rw [t.apply ⟨p, fun m => g (Finset.mem_singleton.1 m ▸ ell), T.isFrobenius v p⟩, ← Complex.ofReal_pow]
    simp [p.ne_zero]⟩, by simp [angleTrace]⟩

theorem HasAngles.exterior (has : HasAngles T σ h w τ Θ) (t : IsTrace ⊤ τ) (u : T.Realises σ ⊤ w τ U) (k : ℕ) :
    HasAngles T σ h (k * w) (exterior k τ) ((Θ.powersetCard k).map Multiset.sum) := by
  obtain ⟨f, a, e⟩ := has
  obtain rfl := a.unique (reads_trace u)
  have tr : IsTrace ⊤ fun k => (U k).trace :=
    ⟨by simp, r, ⟨⟨fun k => U k, IsForm.realised_one u⟩, fun _ _ => u.map_mul trivial trivial⟩, fun _ => rfl⟩
  refine ⟨_, ⟨continuous_exterior tr a.1 k, fun v p g => ?_⟩, fun z => ?_⟩
  · rw [Hodge.exterior, eigenvalues_eq (Z := (eigenvalues τ (T.gal (T.sheet v))).map (σ · / (√(T.prime v) : ℝ) ^ w)) fun i => by
      simpa [t.apply_pow (Subgroup.mem_top _), map_multiset_sum, div_pow, Multiset.sum_map_div, pow_mul'] using u.trace_eq v p g 1 i]
    simp only [Hodge.exterior, Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_div]
    refine congrArg _ (Multiset.map_congr rfl fun s m => ?_)
    simp [map_multiset_prod, (Multiset.mem_powersetCard.1 m).2, pow_mul']
  · have pow (i : ℕ) : (h z).sheet ^ i = (h (z ^ i)).sheet := by induction i <;> simp_all [pow_succ]
    rw [Hodge.exterior, eigenvalues_eq (Z := Θ.map fun k => ((z : ℂ) / ‖(z : ℂ)‖) ^ k) fun i => by
      rw [pow]
      refine (e _).trans ?_
      simp only [angleTrace, Units.val_pow_eq_pow_val, norm_pow, Complex.ofReal_pow, ← div_pow, Multiset.map_map, Function.comp_def]
      simp only [← zpow_natCast, ← zpow_mul, mul_comm]]
    simp only [angleTrace, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun s _ => s.induction (by simp) fun x s ih => by simpa [zpow_add₀] using .inl ih)

end FontaineMazurTheory.Local.Hodge
