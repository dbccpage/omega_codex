import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Character.Constituents
import Gln.Reciprocity.FontaineMazur.Character.Means.Multiplicity

noncomputable section

open Filter FontaineMazurTheory.Character
open scoped ComplexConjugate

namespace FontaineMazurTheory.Local.Hodge

section

variable {G L : Type} [Group G] [Field L] {H T : Subgroup G} {τ c : G → L} {g : G}

def IsCharacterOn (H : Subgroup G) (c : G → L) : Prop := ∃ f : H →* L, ∀ g : H, c g = f g

theorem isCharacterOn_hom (χ : G →* L) : IsCharacterOn H χ := ⟨χ.comp H.subtype, fun _ => rfl⟩

theorem IsCharacterOn.inv : IsCharacterOn H c → IsCharacterOn H c⁻¹ :=
  fun ⟨f, e⟩ => ⟨invMonoidHom.comp f, fun g => congrArg Inv.inv (e g)⟩

def scaled {n : ℕ} (f : H →* L) (ρ : H →* Matrix (Fin n) (Fin n) L) : H →* Matrix (Fin n) (Fin n) L :=
  ⟨⟨fun g => f g • ρ g, by simp⟩, fun a b => by simp [smul_smul, mul_comm]⟩

theorem IsCharacterOn.isTrace : IsCharacterOn H c → IsTrace H τ → IsTrace H (τ * c) :=
  fun ⟨f, e⟩ ⟨zero, n, ρ, tr⟩ => ⟨fun g m => by simp [zero g m], n, scaled f ρ, fun g => by simp [scaled, e, tr, mul_comm]⟩

theorem IsCharacterOn.isIrreducible : IsCharacterOn H c → IsIrreducibleTrace H τ → IsIrreducibleTrace H (τ * c) :=
  fun ⟨f, e⟩ ⟨zero, n, pos, ρ, span, tr⟩ => ⟨fun g m => by simp [zero g m], n, pos, scaled f ρ,
    top_unique <| span.ge.trans <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun g =>
      (Submodule.smul_mem_iff _ ((Group.isUnit g).map f).ne_zero).1 (Submodule.subset_span ⟨g, rfl⟩),
    fun g => by simp [scaled, e, tr, mul_comm]⟩

theorem eigenvalues_res (m : g ∈ T) : eigenvalues (res T τ) g = eigenvalues τ g := by
  simp only [eigenvalues, res, Set.indicator_of_mem (T.pow_mem m _)]

variable [CharZero L]

theorem of_rank_one (h : IsTrace H c) (one : c 1 = 1) : IsCharacterOn H c ∧ IsIrreducibleTrace H c := by
  obtain ⟨zero, n, ρ, tr⟩ := h
  obtain rfl : n = 1 := by simpa [one] using (tr 1).symm
  refine ⟨⟨Matrix.detMonoidHom.comp ρ, fun g => by simp [tr, Matrix.trace]⟩, zero, 1, one_pos, ρ, top_unique fun A _ => ?_, tr⟩
  rw [show A = A 0 0 • ρ 1 by ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)

variable [IsAlgClosed L]

theorem IsCharacterOn.eigenvalues_mul (h : IsCharacterOn H c) (t : IsTrace H τ) (m : g ∈ H) :
    eigenvalues (τ * c) g = (eigenvalues τ g).map (· * c g) := eigenvalues_eq fun i => by
  obtain ⟨f, e⟩ := h
  have : c (g ^ i) = c g ^ i := (e (⟨g, m⟩ ^ i)).trans (by rw [map_pow, ← e])
  simp [t.apply_pow m, this, mul_pow, Multiset.sum_map_mul_right]

theorem eigenvalues_pow (t : IsTrace H τ) (m : g ∈ H) (n : ℕ) : eigenvalues τ (g ^ n) = (eigenvalues τ g).map (· ^ n) :=
  eigenvalues_eq fun i => by simp [← pow_mul, t.apply_pow m]

end

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ m w w' : ℕ} [Fact ℓ.Prime] {H T : Subgroup Gal(Ω/ℚ)}
  {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ} {χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ} {E : Subfield (PadicAlgCl ℓ)}

def Arith (H : Subgroup Gal(Ω/ℚ)) (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) : Prop := ∃ bad, IsArithmetic bad H w τ

theorem good_union {a b : Finset ℕ} {p} {φ : Gal(Ω/ℚ)} (h : IsGoodFrobenius (a ∪ b) p φ) : IsGoodFrobenius a p φ ∧ IsGoodFrobenius b p φ :=
  (Finset.notMem_union.1 h.2).imp (⟨h.1, ·, h.3⟩) (⟨h.1, ·, h.3⟩)

namespace HasTracesIn

theorem mul : HasTracesIn E τ → HasTracesIn E τ' → HasTracesIn E (τ * τ') :=
  fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a ∪ b, fun p φ g i => mul_mem (h p φ (good_union g).1 i) (k p φ (good_union g).2 i)⟩

theorem inv : HasTracesIn E τ → HasTracesIn E τ⁻¹ := .imp fun _ h p φ g i => inv_mem (h p φ g i)

theorem pow (n : ℕ) : HasTracesIn E τ → HasTracesIn E (τ ^ n) := .imp fun _ h p φ g i => pow_mem (h p φ g i) n

theorem res : HasTracesIn E τ → HasTracesIn E (res T τ) := .imp fun _ h p φ g i => by
  by_cases m : φ ^ i ∈ T <;> simp [Character.res, m, h p φ g i]

theorem of_isTate (h : IsTate χ) : HasTracesIn E χ := ⟨{ℓ}, fun p φ g i => by rw [map_pow, h.apply g]; exact pow_mem (natCast_mem E p) i⟩

end HasTracesIn

namespace Divides

theorem zero : Divides m H (0 : Gal(Ω/ℚ) → PadicAlgCl ℓ) := ⟨∅, fun _ _ _ _ _ => by rw [eigenvalues_eq (Z := 0) (by simp)]; simp⟩

theorem add (t : IsTrace H τ) (t' : IsTrace H τ') : Divides m H τ → Divides m H τ' → Divides m H (τ + τ') :=
  fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a ∪ b, fun p φ g i mem α e => (Multiset.mem_add.1 (t.eigenvalues_of_add t' mem ▸ e)).elim
    (h p φ (good_union g).1 i mem α) (k p φ (good_union g).2 i mem α)⟩

theorem one : Divides (m + 1) H τ → Divides 1 H τ := .imp fun _ h p φ g i mem α e => by
  have : (p : PadicAlgCl ℓ) ≠ 0 := mod_cast g.1.ne_zero
  rw [show α / p ^ (i * 1) = α / p ^ (i * (m + 1)) * p ^ (i * m) by field_simp; ring]
  exact (h p φ g i mem α e).mul ((isIntegral_natCast p).pow _)

theorem of_res [T.FiniteIndex] (t : IsTrace H τ) : Divides m T (res T τ) → Divides m H τ := .imp fun _ h p φ g i mem α e => by
  obtain ⟨n, pos, -, k⟩ := T.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero (φ ^ i)
  refine .of_pow pos ?_
  rw [div_pow, ← pow_mul, mul_right_comm]
  refine h p φ g (i * n) (by rwa [pow_mul]) _ ?_
  rw [pow_mul, eigenvalues_res k, eigenvalues_pow t mem]
  exact Multiset.mem_map_of_mem _ e

theorem conjugate [n : T.Normal] (γ) (eq : ∀ g, τ' g = τ (γ⁻¹ * g * γ)) : Divides m T τ → Divides m T τ' := .imp fun _ h p φ g i mem α e => by
  have pow (x : Gal(Ω/ℚ)) (i : ℕ) : (γ⁻¹ * x * γ) ^ i = γ⁻¹ * x ^ i * γ := by simpa using conj_pow (i := i) (a := γ⁻¹) (b := x)
  exact h p _ (g.conj γ) i (pow φ i ▸ n.conj_mem' _ mem γ) α (by simpa only [eigenvalues, pow, eq] using e)

end Divides

theorem eigenvalues_twist (hχ : IsTate χ) (t : IsTrace H τ) {p i : ℕ} {φ} (g : IsGoodFrobenius {ℓ} p φ) (mem : φ ^ i ∈ H) :
    eigenvalues (τ * (⇑χ)⁻¹) (φ ^ i) = (eigenvalues τ (φ ^ i)).map (· / (p : PadicAlgCl ℓ) ^ i) := by
  rw [(isCharacterOn_hom χ).inv.eigenvalues_mul t mem, Pi.inv_apply, map_pow, hχ.apply g]; simp only [div_eq_mul_inv]

theorem divides_twist (hχ : IsTate χ) (t : IsTrace H τ) : Divides m H (τ * (⇑χ)⁻¹) ↔ Divides (m + 1) H τ := by
  constructor <;> refine fun ⟨a, h⟩ => ⟨a ∪ {ℓ}, fun p φ g i mem => ?_⟩ <;>
    simpa only [eigenvalues_twist hχ t (good_union g).2 mem, Multiset.forall_mem_map_iff, div_div, ← pow_add, mul_add_one, add_comm i]
      using h p φ (good_union g).1 i mem

namespace Arith

theorem isTrace (h : Arith H w τ) : IsTrace H τ := h.choose_spec.isTrace

theorem isOpen (h : Arith H w τ) : IsOpen (H : Set Gal(Ω/ℚ)) := h.choose_spec.isOpen

theorem divides_zero (h : Arith H w τ) : Divides 0 H τ := h.imp fun _ h _ _ g i m α e => by simpa using (h.pure g i m α e).1

theorem add : Arith H w τ → Arith H w τ' → Arith H w (τ + τ') :=
  fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a ∪ b, (h.mono Finset.subset_union_left).add (k.mono Finset.subset_union_right)⟩

theorem mul : Arith H w τ → Arith H w' τ' → Arith H (w + w') (τ * τ') :=
  fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a ∪ b, (h.mono Finset.subset_union_left).mul (k.mono Finset.subset_union_right)⟩

variable [IsGalois ℚ Ω]

theorem finiteIndex (h : Arith H w τ) : H.FiniteIndex := h.choose_spec.finiteIndex

theorem res (h : Arith H w τ) (le : T ≤ H) (isOpen : IsOpen (T : Set Gal(Ω/ℚ))) : Arith T w (res T τ) :=
  have ⟨bad, h⟩ := h
  ((eventually_inertiaOutside_le isOpen).and (eventually_ge_atTop bad)).exists.imp fun _ k => (h.mono k.2).restrict le isOpen k.1

theorem of_isSummand [IsAlgClosed Ω] (h : Arith H w τ) (s : IsSummand H τ' τ) : Arith H w τ' := h.imp fun _ k => k.of_isSummand s

theorem two_le (h : Arith H w τ) (d : Divides 1 H τ) (ne : τ 1 ≠ 0) : 2 ≤ w := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, d⟩ := d
  obtain ⟨p, hp, good⟩ := Nat.infinite_setOf_prime.exists_notMem_finset (a ∪ b)
  obtain ⟨g, g'⟩ := good_union (good_frob (Ω := Ω) good hp)
  obtain ⟨i, pos, -, mem⟩ := H.exists_pow_mem_of_index_ne_zero h.finiteIndex.index_ne_zero (Primes.frob Ω p)
  obtain ⟨α, e⟩ := Multiset.exists_mem_of_ne_zero (s := eigenvalues τ (Primes.frob Ω p ^ i)) fun z =>
    ne (by simpa [z] using h.isTrace.apply_pow mem 0)
  obtain ⟨σ⟩ : Nonempty (PadicAlgCl ℓ →+* ℂ) := nonempty_complexEmbedding ..
  have int : IsIntegral ℤ (σ _) := (d p _ g' i mem α e).map σ.toIntAlgHom
  have sq : IsIntegral ℤ (_ * conj (σ _)) := int.mul (int.map (starRingEnd ℂ).toIntAlgHom)
  rw [Complex.mul_conj', ← Complex.ofReal_pow, map_div₀, norm_div, div_pow, (h.pure g i mem α e).2] at sq
  obtain ⟨n, eq⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((CompatibilityTheory.isIntegral_algebraMap_iff (R := ℤ) (x := (p ^ (i * w) / p ^ (i * 2) : ℚ))
    (algebraMap ℚ ℂ).injective).1 (by simpa [pow_mul] using sq))
  rw [eq_div_iff (pow_ne_zero _ (mod_cast g.1.ne_zero)), eq_intCast] at eq
  exact le_of_mul_le_mul_left ((Nat.pow_dvd_pow_iff_le_right g.1.one_lt).1 (Int.natCast_dvd_natCast.1 (Dvd.intro_left n (mod_cast eq)))) pos

omit [IsGalois ℚ Ω] in
theorem twist (h : Arith H (w + 2) τ) (d : Divides 1 H τ) (hχ : IsTate χ) : Arith H w (τ * (⇑χ)⁻¹) := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, d⟩ := d
  replace h := h.mono (Finset.subset_union_left (s₂ := b))
  have t := hχ.isArithmetic.mono (Finset.singleton_subset_iff.2 h.ell_mem)
  have away {p} {φ : Gal(Ω/ℚ)} (g : IsGoodFrobenius (a ∪ b) p φ) : IsGoodFrobenius {ℓ} p φ :=
    ⟨g.1, fun m => g.2 (Finset.mem_singleton.1 m ▸ h.ell_mem), g.3⟩
  refine ⟨a ∪ b, ⟨h.ell_mem, h.isOpen, h.inertia_le, (isCharacterOn_hom χ).inv.isTrace h.isTrace,
    h.continuous.mul (t.continuous.inv₀ fun g => ((Group.isUnit g).map χ).ne_zero),
    fun s m g => by simp only [Pi.mul_apply, Pi.inv_apply, h.unramified s m, t.unramified s m], fun {p φ} g i m => ?_⟩, ?_⟩
  · rw [eigenvalues_twist hχ h.isTrace (away g) m, Multiset.forall_mem_map_iff]
    refine fun α e => ⟨by simpa using d p φ (good_union g).2 i m α e, fun σ => ?_⟩
    have := g.1.pos
    rw [map_div₀, norm_div, div_pow, (h.pure g i m α e).2, map_pow, map_natCast, norm_pow, Complex.norm_natCast, div_eq_iff (by positivity)]
    push_cast; ring
  · obtain ⟨E, fin, mem⟩ := h.rational
    exact ⟨E, fin, fun g i => mul_mem (mem g i) (inv_mem (by rw [map_pow, hχ.apply (away g)]; exact pow_mem (natCast_mem E _) i))⟩

end Arith

variable (E T w) in
def splitOver : AddSubmonoid (Gal(Ω/ℚ) → PadicAlgCl ℓ) := .closure {t | Arith T w t ∧ IsIrreducibleTrace T t ∧ HasTracesIn E t}

theorem Arith.exists_splitOver [IsGalois ℚ Ω] [IsAlgClosed Ω] (h : Arith H w τ) :
    ∃ s : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ), s.Finite ∧ (∀ t ∈ s, ∃ bad H w, IsArithmetic bad H w t) ∧ ∃ U ∈ nhds (1 : Gal(Ω/ℚ)),
      ∀ E, (∀ t ∈ s, HasTracesIn E t) → ∀ T : Subgroup Gal(Ω/ℚ), IsOpen (T : Set Gal(Ω/ℚ)) → ↑T ⊆ U → Character.res T τ ∈ splitOver w T E := by
  obtain ⟨r, rank, -⟩ := have := h.finiteIndex; h.isTrace.exists_rank
  induction r using Nat.strong_induction_on generalizing H τ with | _ r ih => ?_
  by_cases! all : ∀ T ≤ H, IsOpen (T : Set Gal(Ω/ℚ)) → IsIrreducibleTrace T (Character.res T τ)
  · exact ⟨{τ}, Set.toFinite _, by rintro _ rfl; exact ⟨_, _, _, h.choose_spec⟩, H, h.isOpen.mem_nhds H.one_mem, fun E m T o le =>
      AddSubmonoid.subset_closure ⟨h.res le o, all T le o, (m τ rfl).res⟩⟩
  obtain ⟨S, le, o, red⟩ := all
  have a := h.res le o
  have := a.finiteIndex
  obtain ⟨n, t, ht, sum⟩ := a.isTrace.exists_eq_sum
  have small i : ∃ k < r, t i 1 = k := by
    obtain ⟨k, e, -⟩ := (ht i).2.left.exists_rank
    obtain ⟨l, e', zero, -⟩ := (ht i).2.right.exists_rank
    have ne : l ≠ 0 := fun z => red (sub_eq_zero.1 (zero z) ▸ (ht i).1)
    rw [Pi.sub_apply, Character.res, Set.indicator_of_mem S.one_mem, rank, e, sub_eq_iff_eq_add] at e'
    norm_cast at e'
    exact ⟨k, by omega, e⟩
  choose k lt e using small
  choose s fin ar U hU split using fun i => ih _ (lt i) (a.of_isSummand (ht i).2) (e i)
  refine ⟨⋃ i, s i, Set.finite_iUnion fin, fun t m => (Set.mem_iUnion.1 m).elim fun i => ar i t, S ∩ ⋂ i, U i,
    inter_mem (o.mem_nhds S.one_mem) (iInter_mem.2 hU), fun E m T o sub => ?_⟩
  convert sum_mem (t := .univ) fun i _ => split i E (fun t k => m t (Set.mem_iUnion_of_mem i k)) T o fun g k => Set.mem_iInter.1 (sub k).2 i
  ext g
  by_cases k : g ∈ T
  · simpa [Character.res, k, (sub k).1] using congrFun sum g
  · simp [Character.res, k]

end FontaineMazurTheory.Local.Hodge
