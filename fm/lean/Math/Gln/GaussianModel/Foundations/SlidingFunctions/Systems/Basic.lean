import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Constituents

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Filter Topology Set NumberField IsDedekindDomain Matrix
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ p : ℕ} {H H' : Subgroup GalQ} {f f' u v w : GalQ → ℂ} {σ τ g : GalQ}

namespace Systems

theorem usual_of_eventually {Q : ℕ → Prop} (h : ∀ᶠ p in atTop, p.Prime → Q p) : ∀ᶠ p in usual, Q p := by
  obtain ⟨B, b⟩ := eventually_atTop.1 h
  have : (fun _ => 1 : ℝ → ℝ) =o[atTop] fun x => x / Real.log x :=
    (Asymptotics.isLittleO_mul_iff_isLittleO_div (Real.tendsto_log_atTop.eventually_ne_atTop 0)).1 (by simpa using! Real.isLittleO_log_id_atTop)
  refine (Asymptotics.isBigO_of_le' _ (c := B) fun x => ?_).trans_isLittleO this.natCast_atTop
  simp only [Real.norm_natCast, norm_one, mul_one, Nat.cast_le]
  exact (ncard_le_ncard (t := Iio B) (fun p m => not_le.1 fun l => m.1 (b p l m.2.1)) (finite_Iio B)).trans (by simp)

theorem usual_prime : ∀ᶠ p in usual, p.Prime := usual_of_eventually (by simp)
theorem usual_le_atTop : usual ≤ atTop := fun s h => usual_of_eventually (Q := (· ∈ s)) (mem_of_superset h fun _ m _ => m)

theorem finiteIndex_of_isOpen (o : IsOpen (H : Set GalQ)) : H.FiniteIndex := have := H.quotient_finite_of_isOpen o; H.finiteIndex_of_finite_quotient

instance : k.fixingSubgroup.FiniteIndex := finiteIndex_of_isOpen k.fixingSubgroup_isOpen

theorem exists_field (o : IsOpen (H : Set GalQ)) : ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k), k.fixingSubgroup = H := by
  have e := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩
  have := (InfiniteGalois.isOpen_iff_finite (.fixedField H)).1 (by rwa [e])
  exact ⟨_, {}, e⟩

theorem inertia_le_of_isOpen (o : IsOpen (H : Set GalQ)) : ∀ᶠ p : ℕ in atTop, p.Prime → inertia p ≤ H := eventually_inertia_subset (o.mem_nhds H.one_mem)

theorem continuous_char {K n : Type} [Field K] [TopologicalSpace K] [ContinuousAdd K] [Fintype n] (o : IsOpen (H : Set GalQ)) {ρ : H → Matrix n n K}
    (c : Continuous ρ) : Continuous (char ρ) := by
  rw [← continuousOn_univ, ← union_compl_self (H : Set GalQ)]
  exact .union_of_isOpen (continuousOn_iff_continuous_domRestrict.2 (c.matrix_trace.congr fun g => (char_coe ρ g).symm))
    (continuousOn_const.congr fun _ => char_of_notMem ρ) o (H.isClosed_of_isOpen o).isOpen_compl

theorem continuous_unit {K : Type} [Field K] [TopologicalSpace K] (o : IsOpen (H : Set GalQ)) : Continuous (unit H : GalQ → K) :=
  IsClopen.continuous_indicator ⟨H.isClosed_of_isOpen o, o⟩ continuous_const

namespace IsGood
variable {K X Y W : Type} [Field K] {x y : GalQ → K}

theorem comp₂ {x : GalQ → X} {y : GalQ → Y} (h : IsGood ℓ x p) (k : IsGood ℓ y p) (φ : X → Y → W) : IsGood ℓ (fun σ => φ (x σ) (y σ)) p :=
  ⟨h.1, h.2, fun _ m σ => congrArg₂ φ (h.3 m σ) (k.3 m σ)⟩

theorem comp {x : GalQ → X} (h : IsGood ℓ x p) (φ : X → Y) : IsGood ℓ (fun σ => φ (x σ)) p := h.comp₂ h fun _ => φ
theorem add (h : IsGood ℓ x p) (k : IsGood ℓ y p) : IsGood ℓ (x + y) p := h.comp₂ k (· + ·)
theorem mul (h : IsGood ℓ x p) (k : IsGood ℓ y p) : IsGood ℓ (x * y) p := h.comp₂ k (· * ·)

theorem restrict (h : IsGood ℓ x p) (l : inertia p ≤ H) : IsGood ℓ (unit H * x) p :=
  mul ⟨h.1, h.2, fun _ m σ => by by_cases i : σ ∈ H <;> simp [i, H.mul_mem_cancel_right (l m)]⟩ h

theorem of_mem_translates (h : IsGood ℓ x p) (m : y ∈ translates H x) : IsGood ℓ y p := ⟨h.1, h.2, le_kernel_of_mem_translates m h.3⟩

protected theorem dual (h : IsGood ℓ x p) : IsGood ℓ (dual x) p := ⟨h.1, h.2, fun _ m _ => eq_of_mk_eq (f := x) h.3 (by simpa)⟩

protected theorem conjugate (h : IsGood ℓ x p) (g) : IsGood ℓ (conjugate g x) p := ⟨h.1, h.2, fun _ m _ => eq_of_mk_eq (f := x) h.3 (by simpa)⟩

protected theorem induce (h : IsGood ℓ x p) : IsGood ℓ (induce H H' x) p :=
  ⟨h.1, h.2, fun _ m σ => by simp only [induce, Finset.sum_apply, (h.conjugate _).3 m σ]⟩

theorem of_mem [Characters GalQ] (h : IsGood ℓ f p) (c : IsChar H f) (m : u ∈ pieces H f) : IsGood ℓ u p := h.of_mem_translates (c.mem_translates m)

theorem apply_pow {x : GalQ → X} (h : IsGood ℓ x p) (m : τ⁻¹ * σ ∈ inertia p) (j : ℕ) : x (σ ^ j) = x (τ ^ j) :=
  eq_of_mk_eq h.3 (by simp [QuotientGroup.eq.2 m])

theorem frob_pow (h : IsGood ℓ x p) (c : x ∈ classes K ⊤) (s : IsFrobMod p σ) (t : IsFrobMod p τ) (j : ℕ) : x (σ ^ j) = x (τ ^ j) := by
  obtain ⟨g, m⟩ := t.exists_conj h.1 s
  rw [h.apply_pow m, conj_pow, ← c.2 g⁻¹ trivial, inv_mul_cancel_left]

theorem frobAt_pow [Ideals k] {𝔭} {σ τ : k.fixingSubgroup} (h : IsGood ℓ x (primeOf 𝔭)) (c : x ∈ classes K k.fixingSubgroup) (s : IsFrobAt 𝔭 σ)
    (t : IsFrobAt 𝔭 τ) (j : ℕ) : x (σ.1 ^ j) = x (τ.1 ^ j) := by
  obtain ⟨g, m⟩ := Ideals.isFrobAt_exists_conj t s
  rw [h.apply_pow (τ := g * τ * g.1⁻¹) (Ideals.inInertiaAt_inInertia m).mem, conj_pow, ← c.2 _ (inv_mem g.2), inv_mul_cancel_left]

end IsGood

theorem eigen_congr (h : ∀ j : ℕ, u (σ ^ j) = v (τ ^ j)) : eigen u σ = eigen v τ := by
  classical
  exact congrArg (fun a : ℕ → ℂ => if h : ∃ s : Multiset ℂ, ∀ j, a j = (s.map (· ^ j)).sum then h.choose else 0) (funext h)

theorem tendsto_primeOf [Ideals k] : Tendsto (primeOf (k := k)) cofinite atTop :=
  Nat.cofinite_eq_atTop ▸ Tendsto.cofinite_of_finite_preimage_singleton fun p => (idealsOver k p).finite_toSet.subset fun _ => Ideals.mem_idealsOver.2

variable [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ}

theorem mem_adic {x : GalQ → ℚ_[ℓ]} (c : Continuous x) : (fun σ => ι (x σ)) ∈ adic ι := Algebra.subset_adjoin ⟨x, c, rfl⟩

theorem mem_adic_iff : u ∈ adic ι ↔ u ∈ Submodule.span ℂ (along ι '' {x | Continuous x}) := by
  let s : Submonoid (GalQ → ℂ) := (continuousSubmonoid GalQ ℚ_[ℓ]).map (ι.compLeft GalQ)
  have : adic ι = Algebra.adjoin ℂ s := by
    refine congrArg (Algebra.adjoin ℂ) (Set.ext fun _ => ?_)
    exact ⟨fun ⟨x, c, e⟩ => ⟨x, c, e.symm⟩, fun ⟨x, c, e⟩ => ⟨x, c, e.symm⟩⟩
  rw [this, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, s.closure_eq]; rfl

theorem comp_mem_adic (h : u ∈ adic ι) {φ : GalQ → GalQ} (c : Continuous φ) : (fun σ => u (φ σ)) ∈ adic ι := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨_, k, rfl⟩ := h; exact mem_adic (k.comp c)
  | algebraMap a => exact (adic ι).algebraMap_mem a
  | add _ _ _ _ h k => exact (adic ι).add_mem h k
  | mul _ _ _ _ h k => exact (adic ι).mul_mem h k

theorem mem_adic_of_mem_translates (h : f ∈ adic ι) (m : u ∈ translates H f) : u ∈ adic ι :=
  (translates_le (V := (adic ι).toSubmodule)).2 (fun g _ => comp_mem_adic h (continuous_mul_const g)) m

theorem unit_mem_adic (o : IsOpen (H : Set GalQ)) : unit H ∈ adic ι := by
  convert mem_adic (ι := ι) (continuous_unit o); simp [unit_apply]

theorem isClosed_eq_of_adic (h : u ∈ adic ι) (k : v ∈ adic ι) : IsClosed {σ | u σ = v σ} := by
  simpa [sub_eq_zero] using isClosed_zeros ι (mem_adic_iff.1 (sub_mem h k))

theorem eq_of_adic [Densities] (h : u ∈ adic ι) (k : v ∈ adic ι) (e : ∀ᶠ p in usual, ∀ σ, IsFrobenius p σ → u σ = v σ) : u = v :=
  funext ((Densities.chebotarev e).induction (fun σ ⟨_, _, e, f⟩ => e σ f) (isClosed_eq_of_adic h k))

variable (ι) in
def cycloPow (j : ℤ) : GalQ →* ℂ where
  toFun σ := cyclo ι σ ^ j
  map_one' := by simp [cyclo, show (1 : GalQ).toRingEquiv = 1 from rfl]
  map_mul' σ τ := by simp [cyclo, show (σ * τ).toRingEquiv = σ.toRingEquiv * τ.toRingEquiv from rfl, mul_zpow]

@[simp] theorem cycloPow_apply (j σ) : cycloPow ι j σ = cyclo ι σ ^ j := rfl

theorem cyclo_ne_zero : cyclo ι σ ≠ 0 := by simpa using ((Group.isUnit σ).map (cycloPow ι 1)).ne_zero

end Systems

variable [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ}

namespace System
variable (S : System k ℓ) (ι)

def hom : k.fixingSubgroup →* Matrix (Fin S.r) (Fin S.r) ℂ := ι.mapMatrix.toMonoidHom.comp S.ρ.toMonoidHom

theorem f_eq_char : S.f = Systems.char S.ρ.toMonoidHom := rfl
theorem char_hom : Systems.char (S.hom ι) = S.char ι := char_eq (fun _ h => by simp only [char, f, h, dite_false, map_zero]) (by simp [char, f_eq_char, hom, trace])
theorem isSystem : IsSystem ι k.fixingSubgroup (S.char ι) := ⟨k, ‹_›, S, rfl, rfl⟩
theorem isChar : IsChar k.fixingSubgroup (S.char ι) := ⟨_, _, S.char_hom ι⟩
theorem isChar_f : IsChar k.fixingSubgroup S.f := ⟨_, _, S.f_eq_char.symm⟩
theorem continuous_f : Continuous S.f := continuous_char k.fixingSubgroup_isOpen (map_continuous S.ρ)
@[simp] theorem dim_char : dim (S.char ι) = S.r := by simp [← char_hom]

theorem eigen_char (σ : k.fixingSubgroup) : eigen (S.char ι) σ = ((S.ρ σ).charpoly.map ι).roots := by
  rw [← char_hom, Systems.eigen_char, ← charpoly_map]; rfl

@[simp] theorem kernel_char : kernel (S.char ι) = kernel S.f := by ext; simp [mem_kernel, char, ι.injective.eq_iff]

variable {S ι}

theorem Good.inertia_le (h : S.Good p) : inertia p ≤ k.fixingSubgroup :=
  (Motives.inertia_le (InfiniteGalois.fixingSubgroup_isClosed k)).2 fun _ m => (h.unramified m).1

theorem goodAt_iff [Ideals k] {𝔭} : S.GoodAt 𝔭 ↔ S.Good (primeOf 𝔭) :=
  ⟨fun ⟨_, g, m⟩ => (Ideals.natCast_mem g.1).1 m ▸ g, fun g => ⟨_, g, (Ideals.natCast_mem g.1).2 rfl⟩⟩

variable [Links S]

theorem Good.isGood (h : S.Good p) (ι : ℚ_[ℓ] →+* ℂ) : IsGood ℓ (S.char ι) p := (Links.good_iff.1 h).2.comp ι

theorem isGood_iff (r : 0 < S.r) : IsGood ℓ (S.char ι) p ↔ S.Good p :=
  ⟨fun h => Links.good_iff.2 ⟨h.3.trans ((S.isChar ι).kernel_le (by simpa [← (S.isChar ι).cast_dim] using r.ne')), h.1, h.2, by simpa using h.3⟩, (·.isGood ι)⟩

variable (S) in
theorem eventually_goodAt [Ideals k] : ∀ᶠ 𝔭 in cofinite, S.GoodAt 𝔭 :=
  (tendsto_primeOf.eventually Links.eventually_good).mono fun 𝔭 h => goodAt_iff.2 (h (Ideals.prime_primeOf 𝔭))

end System

namespace Systems
namespace IsSystem

theorem isChar (h : IsSystem ι H f) : IsChar H f := by obtain ⟨k, _, S, rfl, rfl⟩ := h; exact S.isChar ι
theorem isOpen (h : IsSystem ι H f) : IsOpen (H : Set GalQ) := by obtain ⟨k, _, -, rfl, -⟩ := h; exact k.fixingSubgroup_isOpen
theorem finiteIndex (h : IsSystem ι H f) : H.FiniteIndex := finiteIndex_of_isOpen h.isOpen
protected theorem mem_adic (h : IsSystem ι H f) : f ∈ adic ι := by obtain ⟨k, _, S, rfl, rfl⟩ := h; exact mem_adic S.continuous_f

theorem exists_system (h : IsSystem ι H f) (e : k.fixingSubgroup = H) : ∃ S : System k ℓ, S.char ι = f := by
  obtain ⟨k', _, S, rfl, h⟩ := h
  obtain rfl : k = k' := by simpa only [InfiniteGalois.fixedField_fixingSubgroup] using congrArg IntermediateField.fixedField e
  exact ⟨S, h⟩

theorem exists_rational (h : IsSystem ι ⊤ f) : ∃ S : System ⊥ ℓ, S.char ι = f := h.exists_system (by simp)

variable [Calculus]

theorem eventually_good (h : IsSystem ι H f) : ∀ᶠ p : ℕ in atTop, p.Prime → IsGood ℓ f p := by
  obtain ⟨k, _, S, rfl, rfl⟩ := h; exact (Links.eventually_good (S := S)).mono fun _ g h => (g h).isGood ι

theorem add (h : IsSystem ι H f) (k : IsSystem ι H f') : IsSystem ι H (f + f') := Operations.add h k
theorem mul (h : IsSystem ι H f) (k : IsSystem ι H f') : IsSystem ι H (f * f') := Operations.mul h k
theorem restrict (h : IsSystem ι H' f) (l : H ≤ H') (o : IsOpen (H : Set GalQ)) : IsSystem ι H (unit H * f) := Operations.restrict h l o
protected theorem conjugate (h : IsSystem ι H f) (e : ∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) : IsSystem ι H' (conjugate g f) := Operations.conjugate h g e
protected theorem induce (h : IsSystem ι H f) (l : H ≤ H') : IsSystem ι H' (induce H H' f) := Operations.induce h l
protected theorem unit (o : IsOpen (H : Set GalQ)) : IsSystem ι H (unit H) := by simpa using (Operations.one (ι := ι)).restrict le_top o

theorem sum {X : Type} {s : Finset X} {f : X → GalQ → ℂ} (o : IsOpen (H : Set GalQ)) (h : ∀ i ∈ s, IsSystem ι H (f i)) : IsSystem ι H (∑ i ∈ s, f i) :=
  s.sum_induction _ _ (fun _ _ => add) (Operations.zero o) h

theorem nsmul (h : IsSystem ι H f) (j : ℕ) : IsSystem ι H (j • f) := by
  simpa only [Finset.sum_const, Finset.card_range] using sum (s := .range j) h.isOpen fun _ _ => h

theorem pow_mul (h : IsSystem ι H' f') (k : IsSystem ι H f) (l : H ≤ H') : ∀ j : ℕ, IsSystem ι H (f' ^ j * f)
  | 0 => by simpa
  | j + 1 => by convert (h.restrict l k.isOpen).mul (h.pow_mul k l j) using 1; nth_rw 1 [← k.isChar.unit_mul]; ring

theorem pow (h : IsSystem ι H f) {j : ℕ} (n : j ≠ 0) : IsSystem ι H (f ^ j) := by simpa only [pow_sub_one_mul n] using h.pow_mul h le_rfl (j - 1)

theorem twist (h : IsSystem ι H f) (j : ℕ) : IsSystem ι H (⇑(cycloPow ι j) * f) := by
  convert Operations.cyclo.pow_mul h le_top j; ext; simp

end IsSystem

theorem cyclo_frobAt [Calculus] {𝔭} {σ : k.fixingSubgroup} (h : IsFrobAt 𝔭 σ) (l : inertia (primeOf 𝔭) ≤ k.fixingSubgroup) (n : primeOf 𝔭 ≠ ℓ) :
    cyclo ι σ = normOf 𝔭 := by
  obtain ⟨τ, s, m⟩ := Ideals.isFrobAt_exists_pow h l
  have q : (primeOf 𝔭).Prime := Ideals.prime_primeOf 𝔭
  simpa [eq_of_mem_kernel ((Operations.isGood_cyclo (ι := ι) q n).3 m), Operations.cyclo_frob q n s.1.mod, Ideals.normOf_eq] using
    map_pow (cycloPow ι 1) τ (degOf 𝔭)

namespace IsMotive

theorem isIrr (h : IsMotive ι H u) : IsIrr H u := let ⟨_, _, m⟩ := h; isIrr_of_mem m
theorem isChar (h : IsMotive ι H u) : IsChar H u := h.isIrr.isChar
theorem isOpen (h : IsMotive ι H u) : IsOpen (H : Set GalQ) := let ⟨_, s, _⟩ := h; s.isOpen
theorem finiteIndex (h : IsMotive ι H u) : H.FiniteIndex := finiteIndex_of_isOpen h.isOpen

variable [Calculus]

protected theorem mem_adic (h : IsMotive ι H u) : u ∈ adic ι := let ⟨_, s, m⟩ := h; mem_adic_of_mem_translates s.mem_adic (s.isChar.mem_translates m)

theorem eventually_good (h : IsMotive ι H u) : ∀ᶠ p : ℕ in atTop, p.Prime → IsGood ℓ u p :=
  let ⟨_, s, m⟩ := h; s.eventually_good.mono fun _ g h => (g h).of_mem s.isChar m

protected theorem unit (o : IsOpen (H : Set GalQ)) : IsMotive ι H (unit H) := ⟨_, .unit o, by simp [isIrr_unit.pieces_eq]⟩

theorem twist (h : IsMotive ι H u) (j : ℕ) : IsMotive ι H (⇑(cycloPow ι j) * u) :=
  let ⟨_, s, m⟩ := h; ⟨_, s.twist j, s.isChar.pieces_twist _ ▸ Multiset.mem_map_of_mem _ m⟩

protected theorem conjugate (h : IsMotive ι H u) (e : ∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) : IsMotive ι H' (conjugate g u) :=
  let ⟨_, s, m⟩ := h; ⟨_, s.conjugate e, s.isChar.pieces_conjugate e ▸ Multiset.mem_map_of_mem _ m⟩

theorem of_mul (h : IsMotive ι H u) (k : IsMotive ι H v) (i : w ∈ pieces H (u * v)) : IsMotive ι H w :=
  let ⟨_, s, m⟩ := h; let ⟨_, t, n⟩ := k
  ⟨_, s.mul t, s.isChar.pieces_mul t.isChar ▸ Multiset.mem_bind.2 ⟨u, m, Multiset.mem_bind.2 ⟨v, n, i⟩⟩⟩

theorem of_restrict (h : IsMotive ι H' u) (l : H ≤ H') (o : IsOpen (H : Set GalQ)) (i : w ∈ pieces H (unit H * u)) : IsMotive ι H w :=
  let ⟨_, s, m⟩ := h; ⟨_, s.restrict l o, s.isChar.pieces_restrict l ▸ Multiset.mem_bind.2 ⟨u, m, i⟩⟩

theorem of_induce (h : IsMotive ι H u) (l : H ≤ H') (i : w ∈ pieces H' (induce H H' u)) : IsMotive ι H' w :=
  have := h.finiteIndex; let ⟨_, s, m⟩ := h; ⟨_, s.induce l, s.isChar.pieces_induce l ▸ Multiset.mem_bind.2 ⟨u, m, i⟩⟩

end IsMotive
end Systems

namespace Motive
variable [Calculus] {S S' : System k ℓ} (U : Motive S ι)

theorem char_mem : U.char ∈ pieces k.fixingSubgroup (S.char ι) := Links.mem_pieces.2 ⟨U, rfl⟩

theorem isMotive : IsMotive ι k.fixingSubgroup U.char := ⟨_, S.isSystem ι, U.char_mem⟩

theorem isTwist_iff (U' : Motive S' ι) : U.IsTwist U' ↔ ∃ j, U'.char = ⇑(cycloPow ι j) * U.char := exists_congr fun j => by
  have := Characters.mem_pieces_iff_hom (irreducible_twistRep U.irreducible (cycloPow ι j)) (ρ := U'.ρ) fun V s => (U'.irreducible.2 V s).elim (fun e => ⟨⊤, fun _ _ _ => trivial, e ▸ isCompl_bot_top⟩)
    fun e => ⟨⊥, by simp [IsStable], e ▸ isCompl_top_bot⟩
  rw [char_twistRep, IsIrr.pieces_eq ⟨_, _, U'.irreducible, rfl⟩, Multiset.mem_singleton, eq_comm] at this
  simpa [twistRep] using this.symm

omit [Calculus] in
theorem isPower_iff : U.IsPower ↔ ∃ j, U.char = unit k.fixingSubgroup * ⇑(cycloPow ι j) := exists_congr fun j => by
  obtain ⟨d, ρ, i, -⟩ := U
  constructor <;> intro h
  · obtain rfl : d = 1 := by
      have : Nonempty (Fin d) := ⟨0, i.1⟩
      have := (i.2 (ℂ ∙ 1) fun σ x m => by simpa [show ρ σ = _ from h σ, smul_mulVec] using Submodule.smul_mem _ _ m).resolve_left (by simp)
      have e := finrank_span_singleton (K := ℂ) (one_ne_zero (α := Fin d → ℂ))
      rw [this] at e; simpa using e
    exact char_eq (fun _ h => by simp [unit_of_notMem h]) fun σ => by simp [show ρ σ = _ from h σ, unit_of_mem σ.2]
  · obtain rfl : d = 1 := by simpa [char_one, -cycloPow_apply] using congrFun h 1
    intro σ; ext a b
    simpa [Subsingleton.elim a 0, Subsingleton.elim b 0, trace, unit_of_mem σ.2] using congrFun h σ

end GaussianFoundations.SlidingFunctions.Motive
