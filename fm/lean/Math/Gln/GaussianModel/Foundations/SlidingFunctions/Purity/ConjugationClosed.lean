import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open GaussianFoundations.Motives Systems Filter Polynomial
open scoped Classical
variable {k : IntermediateField ℚ Qbar} [NumberField k] {p ℓ j : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {σ : GalQ} {z : ℂ}
  {f u v : GalQ → ℂ} {H : Subgroup GalQ} {τ : ℂ ≃+* ℂ}

theorem exists_int (i : IsIntegral ℤ z) (h : ∀ τ : ℂ ≃+* ℂ, τ z = z) : ∃ a : ℤ, z = a := by
  have q : IsIntegral ℚ z := i.tower_top
  have : (minpoly ℚ z).aroots ℂ ≤ {z} := (Multiset.le_iff_subset (nodup_roots (minpoly.irreducible q).separable.map)).2 fun x m => by
    obtain ⟨τ, rfl⟩ := Relations.exists_automorphism_root m
    simp [h]
  have := Multiset.card_le_card this
  rw [IsAlgClosed.card_aroots_eq_natDegree] at this
  obtain ⟨x, rfl⟩ := minpoly.natDegree_eq_one_iff.1 (this.antisymm (minpoly.natDegree_pos q))
  exact i.exists_int_iff_exists_rat.1 ⟨x, rfl⟩

theorem usual_of_cofinite {Q : ℕ → Prop} (h : ∀ᶠ p : Nat.Primes in cofinite, Q p) : ∀ᶠ p in usual, Q p :=
  usual_of_eventually (eventually_primes_iff.1 h)

variable [Calculus]

theorem eventually_good (S : System k ℓ) : ∀ᶠ p : Nat.Primes in cofinite, S.Good p := eventually_primes_iff.2 Links.eventually_good

theorem mem_eigen (c : IsChar H f) (m : u ∈ pieces H f) (i : σ ∈ H) (e : z ∈ eigen u σ) : z ∈ eigen f σ :=
  c.eigen_eq_bind i ▸ Multiset.mem_bind.2 ⟨u, m, e⟩

theorem r_pos (m : u ∈ pieces H (S.char ι)) : 0 < S.r := Nat.pos_of_ne_zero fun z => by
  simp [(S.isChar ι).eq_zero_of_dim (by simpa)] at m

theorem eq_of_traces (S : System k ℓ) (h : IsIrr H u) (h' : IsIrr H v) (a : u ∈ adic ι) (a' : v ∈ adic ι) {m n : ℕ} (pos : 0 < m)
    (e : ∀ σ, S.FrobPow σ → m * u σ = n * v σ) : u = v ∧ m = n := by
  have : m • u = n • v := eq_of_adic (nsmul_mem a m) (nsmul_mem a' n) <|
    (usual_of_cofinite (eventually_good S)).mono fun p g σ f => by simpa using e σ (g.frobPow f.mod)
  have := congrArg (fun f => (pieces H f).count u) this
  simp only [h.isChar.pieces_nsmul, h'.isChar.pieces_nsmul, h.pieces_eq, h'.pieces_eq, Multiset.count_nsmul,
    Multiset.count_singleton] at this
  grind

theorem conjugates_inj {u' : GalQ → ℂ} (m : u ∈ pieces k.fixingSubgroup (S.char ι)) (m' : u' ∈ pieces k.fixingSubgroup (S.char ι))
    (h : S.Conjugates ι τ u v) (h' : S.Conjugates ι τ u' v) : u = u' :=
  (eq_of_traces S (isIrr_of_mem m) (isIrr_of_mem m') (IsMotive.mem_adic ⟨_, S.isSystem ι, m⟩) (IsMotive.mem_adic ⟨_, S.isSystem ι, m'⟩)
    (mult_pos.2 m) fun σ f => τ.injective <| by simpa only [map_mul, map_natCast] using (h.eq f).trans (h'.eq f).symm).1

variable [IntegerFacts]

theorem exists_poly (ι : ℚ_[ℓ] →+* ℂ) (g : S.Good p) (h : IsFrobMod p σ) (m : σ ^ j ∈ k.fixingSubgroup) :
    ∃ Q : ℤ[X], Q.Monic ∧ eigen (S.char ι) (σ ^ j) = Q.aroots ℂ ∧ ∀ β, SmallTraces S.ρ β → ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ ((p : ℝ) ^ β) ^ j := by
  obtain ⟨Q, e, b⟩ := IntegerFacts.charpoly_pow g h m
  refine ⟨Q, monic_of_injective (RingHom.injective_int _) (e ▸ Matrix.charpoly_monic _), (S.eigen_char ι ⟨_, m⟩).trans ?_, b⟩
  rw [e, Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℤ ℂ)]

section
variable (g : S.Good p) (h : IsFrobMod p σ) (m : σ ^ j ∈ k.fixingSubgroup) (e : z ∈ eigen (S.char ι) (σ ^ j))
include g h m e

theorem isIntegral_eigen : IsIntegral ℤ z := by
  obtain ⟨Q, mo, r, -⟩ := exists_poly ι g h m
  exact ⟨Q, mo, (mem_aroots.1 (r ▸ e)).2⟩

theorem map_mem_eigen (τ : ℂ ≃+* ℂ) : τ z ∈ eigen (S.char ι) (σ ^ j) := by
  obtain ⟨Q, -, r, -⟩ := exists_poly ι g h m
  rw [r, mem_aroots] at e ⊢
  exact ⟨e.1, (aeval_algHom_apply τ.toRingHom.toIntAlgHom z Q).trans (by simp [e.2])⟩

theorem norm_eigen_le {β} (s : SmallTraces S.ρ β) : ‖z‖ ≤ ((p : ℝ) ^ β) ^ j := by
  obtain ⟨Q, -, r, b⟩ := exists_poly ι g h m
  exact b β s z (r ▸ e)

end

variable [Relations]

theorem isSystem_filter (S : System k ℓ) (P : (GalQ → ℂ) → Prop) [DecidablePred P]
    (h : ∀ τ u v, u ∈ pieces k.fixingSubgroup (S.char ι) → S.Conjugates ι τ u v → P u → P v) :
    IsSystem ι k.fixingSubgroup ((pieces k.fixingSubgroup (S.char ι)).filter P).sum := by
  set H := k.fixingSubgroup
  set s := (pieces H (S.char ι)).filter P
  have irr (u) (m : u ∈ s) : IsIrr H u := isIrr_of_mem (Multiset.mem_of_mem_filter m)
  have c : IsChar H s.sum := .multiset_sum fun u m => (irr u m).isChar
  have e : s.sum = ∑ u ∈ s.toFinset, mult H (S.char ι) u • u := (Finset.sum_multiset_count s).trans <| Finset.sum_congr rfl fun u m => by
    rw [Multiset.count_filter_of_pos (Multiset.of_mem_filter (Multiset.mem_toFinset.1 m))]; rfl
  have e' (σ) : ∑ u ∈ s.toFinset, mult H (S.char ι) u * u σ = s.sum σ := by simp [e]
  obtain ⟨β, small⟩ := S.small
  refine e ▸ Operations.part (S.isSystem ι) _ (⌈β⌉₊ + 1) ?_
  filter_upwards [usual_of_cofinite (eventually_good S), usual_le_atTop (eventually_ge_atTop (dim s.sum))] with p g (l : _ ≤ _) σ f
  rw [e']
  by_cases i : σ ∈ H
  swap; · exact ⟨0, by simp [c.eq_zero i], by simp⟩
  have sub (z) (m : z ∈ eigen s.sum σ) : z ∈ eigen (S.char ι) (σ ^ 1) := by
    rw [c.eigen_eq_bind i, Characters.pieces_sum irr, Multiset.mem_bind] at m
    obtain ⟨u, m, e⟩ := m
    simpa using mem_eigen (S.isChar ι) (Multiset.mem_of_mem_filter m) i e
  obtain ⟨a, ha⟩ := exists_int (c.sum_eigen i ▸ IsIntegral.multiset_sum fun z m => isIntegral_eigen g f.mod (pow_mem i 1) (sub z m)) fun τ => by
    choose! π k using (S.relations ι).conjugates τ
    have mem {u} : u ∈ s.toFinset ↔ u ∈ pieces H (S.char ι) ∧ P u := by simp [s]
    have maps : Set.MapsTo π s.toFinset s.toFinset := fun u m => have ⟨a, b⟩ := mem.1 m; mem.2 ⟨(k u a).mem, h _ _ _ a (k u a) b⟩
    have inj : Set.InjOn π s.toFinset := fun u m v n e => conjugates_inj (mem.1 m).1 (mem.1 n).1 (k u (mem.1 m).1) (e ▸ k v (mem.1 n).1)
    rw [← e', map_sum]
    exact Finset.sum_nbij π maps inj (Finset.surjOn_of_injOn_of_card_le π maps inj le_rfl) fun u m => by
      simpa using (k u (mem.1 m).1).eq (g.frobPow f.mod)
  have := c.norm_le i fun z m => norm_eigen_le g f.mod (pow_mem i 1) (sub z m) small
  have one : (1 : ℝ) ≤ p := mod_cast g.prime.pos
  grw [ha, pow_one, Complex.norm_intCast, l, Nat.le_ceil β, Real.rpow_natCast, ← pow_succ'] at this
  exact ⟨a, ha, mod_cast this⟩

theorem exists_without (h : IsSystem ι ⊤ f) : ∃ S : System ⊥ ℓ, S.char ι = ((pieces ⊤ f).filter (∀ j, · ≠ ⇑(cycloPow ι j))).sum ∧
    ∀ u, u ∈ pieces ⊤ (S.char ι) ↔ u ∈ pieces ⊤ f ∧ ∀ j, u ≠ cycloPow ι j := by
  obtain ⟨S, rfl⟩ := h.exists_rational
  have := isSystem_filter (ι := ι) S (∀ j, · ≠ ⇑(cycloPow ι j)) fun τ u v m c n j e => n j <| by
    simpa [mul_cyclo_zpow, -one_mul] using (S.relations ι).power (τ := τ) j m (by simpa [mul_cyclo_zpow, e, -one_mul] using c)
  rw [IntermediateField.fixingSubgroup_bot] at this
  obtain ⟨S', e⟩ := this.exists_rational
  exact ⟨S', e, fun u => by rw [e, Characters.pieces_sum fun _ m => isIrr_of_mem (Multiset.mem_of_mem_filter m), Multiset.mem_filter]⟩

end GaussianFoundations.SlidingFunctions.Rankin
