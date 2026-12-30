import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.ConjugationClosed
import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Cancellation

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open GaussianFoundations.Motives Systems Filter Real NumberField IsDedekindDomain
open IntermediateField (fixingSubgroup_bot)
open scoped Classical
variable {k : IntermediateField ℚ Qbar} [NumberField k] {p ℓ j : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {σ : GalQ} {z : ℂ}
  {f u v : GalQ → ℂ} {H : Subgroup GalQ} {M : Coefs ℓ} {w : ℤ}

theorem int_eq {S : System k ℓ} (of : M.IsModuleOfSystem S) {a : ℤ} (e : S.f σ = a) : M.int M.f 0 σ = a := by
  have h : M.form 0 σ ⬝ᵥ M.f = a := Subtype.ext ((of σ).trans e)
  have x : ∃ a : ℤ, M.form 0 σ ⬝ᵥ M.f = a := ⟨a, h⟩
  simp only [Coefs.int, x, dite_true]
  exact_mod_cast x.choose_spec.symm.trans h

theorem isFrobenius_normOf {𝔭} {σ : k.fixingSubgroup} (h : IsFrobAt 𝔭 σ) : IsFrobenius (normOf 𝔭) σ := by
  obtain ⟨P, a, b, c⟩ := h
  exact ⟨P, a, by simpa [normOf] using (P.mem_of_liesOver 𝔭.asIdeal _).1 𝔭.asIdeal.absNorm_mem, c⟩

theorem isSystem_top (S : System ⊥ ℓ) (ι) : IsSystem ι ⊤ (S.char ι) := by simpa using S.isSystem ι

def tr (f : GalQ → ℂ) (p : ℕ) : ℝ := (f (frobOf p)).re

variable [Calculus]

theorem mult_cycloPow {g : GalQ → ℂ} (c : IsChar ⊤ f) (d : IsChar ⊤ g) (w) :
    mult ⊤ (f * g) (cycloPow ι w) = ((pieces ⊤ g).map fun u => mult ⊤ f (⇑(cycloPow ι w) * dual u)).sum := by
  refine (d.map_eq (fun g => mult ⊤ (f * g) (cycloPow ι w)) fun x y a b => by simp only [mul_add, (c.mul a).mult_add (c.mul b)]).trans ?_
  refine congrArg _ (Multiset.map_congr rfl fun u m => ?_)
  have i := (isIrr_of_mem m).dual.twist (cycloPow ι w)
  rw [← Products.mult_mul_dual c i, ← (c.mul i.isChar.dual).mult_twist (cycloPow ι w)]
  congr 1 <;> funext σ
  · have : cycloPow ι w σ ≠ 0 := zpow_ne_zero _ cyclo_ne_zero
    simp only [Pi.mul_apply, dual, inv_inv, map_inv]; field_simp
  · simp

theorem cycloPow_frob (hp : p.Prime) (n : p ≠ ℓ) (h : IsFrobMod p σ) : cycloPow ι w σ = (p : ℂ) ^ w := by
  rw [cycloPow_apply, Operations.cyclo_frob hp n h]

variable [IntegerFacts]

theorem cast_int {S : System k ℓ} (ι) (of : M.IsModuleOfSystem S) (g : S.Good p) (h : IsFrobMod p σ) : M.int M.f 0 σ = S.char ι σ := by
  obtain ⟨a, e, -⟩ := IntegerFacts.f_pow g h 1
  rw [pow_one] at e
  simp [int_eq of e, System.char, e]

section
variable {S : System ⊥ ℓ}

theorem char_frob (g : S.Good p) (h : IsFrobMod p σ) : S.char ι σ = tr (S.char ι) p := by
  have := (g.isGood ι).frob_pow (isSystem_top S ι).isChar.mem_classes h (isFrobenius_frobOf g.prime).mod 1
  obtain ⟨a, e, -⟩ := IntegerFacts.f_pow g h 1
  simp only [pow_one] at this e
  rw [tr, ← this]
  simp [System.char, e]

theorem int_tr (ι) (of : M.IsModuleOfSystem S) : ∀ᶠ p : Nat.Primes in cofinite, ∀ σ, IsFrobMod p σ → M.int M.f 0 σ = tr (S.char ι) p :=
  (eventually_good S).mono fun _ g _ h => mod_cast (cast_int ι of g h).trans (char_frob g h)

theorem grows_of_small {β} (h : SmallTraces S.ρ β) : Grows (fun p => tr (S.char ι) p) β := by
  refine grows_of_eventually (C := S.r) ((eventually_good S).mono fun p g => ?_)
  obtain ⟨a, e, l⟩ := IntegerFacts.f_pow g (isFrobenius_frobOf g.prime).mod 1
  rw [pow_one] at e
  simpa [tr, System.char, e, rpow_def_of_pos (Integers.prime_pos p), mul_comm] using l β h

theorem small_of_grows {β} (h : Grows (fun p => tr (S.char ι) p) β) : SmallTraces S.ρ β := by
  obtain ⟨C, -, h⟩ := h
  refine ⟨C, Densities.densityOne_iff.2 <| (usual_of_cofinite (eventually_good S)).mono ?_⟩
  rintro _ g 𝔭 rfl σ f
  have f := (isFrobenius_normOf f).mod
  obtain ⟨a, e, -⟩ := IntegerFacts.f_pow g f 1
  rw [pow_one] at e
  have t : (a : ℂ) = tr (S.char ι) (normOf 𝔭) := by rw [← char_frob g f]; simp [System.char, e]
  refine ⟨a, by simpa only [System.f, σ.2, dite_true] using e, ?_⟩
  rw [show (a : ℝ) = tr (S.char ι) (normOf 𝔭) from mod_cast t, rpow_def_of_pos (mod_cast g.prime.pos), mul_comm _ β]
  exact h ⟨_, g.prime⟩

variable [Relations] [Cancellation ℓ]

theorem small_of_square (r : 0 < S.r) {γ : ℝ} (h : ∀ j : ℤ, ⇑(cycloPow ι j) ∈ pieces ⊤ (S.char ι * S.char ι) → j ≤ 2 * γ) :
    SmallTraces S.ρ γ := by
  have sq := (isSystem_top S ι).mul (isSystem_top S ι)
  obtain ⟨S', e, mem⟩ := exists_without sq
  obtain ⟨M, of, t⟩ := Links.exists_coefs r
  obtain ⟨β, b⟩ := S.small
  refine small_of_grows (ι := ι) (rankin (b := fun p => tr (S'.char ι) p) (grows_of_small b) (Cancellation.flat of t (int_tr ι of)) ?_ ?_)
  · obtain z | r := S'.r.eq_zero_or_pos
    · simp [(S'.isChar ι).eq_zero_of_dim (by simpa), tr, Cancels]
    obtain ⟨M, of, t⟩ := Links.exists_coefs r
    exact Cancellation.cancels (ι := ι) of t (fun j m => ((mem _).1 m).2 j rfl) (IntegerFacts.integral of t).trace (int_tr ι of)
  have s := Multiset.sum_filter_add_sum_filter_not (s := pieces ⊤ (S.char ι * S.char ι)) (∀ j, · ≠ ⇑(cycloPow ι j))
  rw [← e, sq.isChar.sum_pieces, ← eq_sub_iff_add_eq'] at s
  set rest := (pieces ⊤ (S.char ι * S.char ι)).filter fun a => ¬∀ j, a ≠ ⇑(cycloPow ι j)
  refine grows_of_eventually (C := rest.card) ?_
  filter_upwards [eventually_good S, eventually_good S'] with p g g'
  have f := (isFrobenius_frobOf p.2).mod
  have := congrArg (‖· (frobOf p)‖) s
  simp only [Pi.sub_apply, Pi.mul_apply, char_frob g f, char_frob g' f, Pi.multiset_sum_apply] at this
  norm_cast at this
  rw [_root_.sq, ← Real.norm_eq_abs, ← this]
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (exp (2 * γ * log p)) ?_).trans (by simp))
  simp only [Multiset.forall_mem_map_iff, rest, Multiset.mem_filter, not_forall, not_not]
  rintro _ ⟨m, j, rfl⟩
  rw [cycloPow_frob p.2 g.ne f, norm_zpow, Complex.norm_natCast, ← rpow_intCast, rpow_def_of_pos (Integers.prime_pos p), mul_comm]
  grw [h j m]

theorem exists_pair (ι : ℚ_[ℓ] →+* ℂ) (r : 0 < S.r) :
    ∃ w : ℤ, SmallTraces S.ρ (w / 2) ∧ ∃ u ∈ pieces ⊤ (S.char ι), ⇑(cycloPow ι w) * dual u ∈ pieces ⊤ (S.char ι) := by
  obtain ⟨p, g⟩ := (eventually_good S).exists
  have f := (isFrobenius_frobOf p.2).mod
  have c := (isSystem_top S ι).isChar
  have one : (1 : ℝ) < p := mod_cast p.2.one_lt
  have fin : {j | ⇑(cycloPow ι j) ∈ pieces ⊤ (S.char ι * S.char ι)}.Finite := (Multiset.finite_toSet _).preimage fun a _ b _ e => by
    have := congrArg (‖· (frobOf p)‖) e
    simp only [cycloPow_frob p.2 g.ne f, norm_zpow, Complex.norm_natCast] at this
    exact (zpow_right_strictMono₀ one).injective this
  obtain ⟨w, m, top⟩ := Set.exists_max_image _ id fin <| by
    by_contra no
    obtain ⟨z, e⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < (eigen (S.char ι) (frobOf p ^ 1)).card by simpa [c.card_eigen trivial])
    have := norm_eigen_le g f (by simp) e (small_of_square (ι := ι) (γ := logb p ‖z‖ - 1) r fun j m => (no ⟨j, m⟩).elim)
    rw [pow_one, ← logb_le_iff_le_rpow one (norm_pos_iff.2 (c.mem_eigen_dual trivial e).1)] at this
    linarith
  refine ⟨w, small_of_square (ι := ι) r fun j m => by rw [mul_div_cancel₀ _ two_ne_zero]; exact_mod_cast top j m, ?_⟩
  have := (mult_pos.2 m).ne'
  rw [mult_cycloPow c c] at this
  contrapose! this
  exact Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun u m => mult_eq_zero.2 (this u m))

theorem pure_rational (m : u ∈ pieces ⊤ (S.char ι)) :
    ∃ w, ∀ p σ, S.Good p → IsFrobMod p σ → ∀ z ∈ eigen u σ, ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ = radius p w := by
  obtain ⟨S', good, m, -, conj⟩ := (S.relations ι).orbit u (by simpa)
  obtain ⟨w, small, v, a, b⟩ := exists_pair ι (r_pos m)
  obtain ⟨κ, k⟩ := conj u m v (by simpa)
  refine ⟨w, fun p σ g f z e τ => ?_⟩
  have g := good p g
  have c := (isSystem_top S' ι).isChar
  have le {y} (e : y ∈ eigen (S'.char ι) σ) (τ : ℂ ≃+* ℂ) : ‖τ y‖ ≤ radius p w := by
    simpa [radius] using norm_eigen_le (j := 1) (ι := ι) g f (by simp) (map_mem_eigen g f (by simp) (by simpa) τ) small
  have i := (isIrr_of_mem a).isChar
  obtain ⟨n, d⟩ := i.mem_eigen_dual trivial (((S'.relations ι).eigen z m k (g.frobPow f) (by simp)).2 e)
  have := le (mem_eigen c b trivial (i.dual.eigen_twist trivial _ ▸ Multiset.mem_map_of_mem _ d)) (κ.symm.trans τ)
  simp only [cycloPow_frob g.prime g.ne f, map_mul, map_zpow₀, map_natCast, map_inv₀, RingEquiv.trans_apply, κ.symm_apply_apply, norm_mul,
    norm_zpow, Complex.norm_natCast, norm_inv, ← radius_sq] at this
  rw [mul_inv_le_iff₀ (by simpa using n), sq, mul_le_mul_iff_right₀ (radius_pos g.prime w)] at this
  exact (le (mem_eigen c (by simpa using m) trivial e) τ).antisymm this

end

omit [IntegerFacts] in
theorem exists_induced (S : System k ℓ) (ι) : ∃ S' : System ⊥ ℓ, S'.char ι = induce k.fixingSubgroup ⊤ (S.char ι) ∧
    S'.r = k.fixingSubgroup.index * S.r ∧ ∀ {p}, S.Good p → S'.Good p := by
  obtain ⟨S', e⟩ := ((S.isSystem ι).induce le_top).exists_rational
  refine ⟨S', e, ?_, fun g => Links.good_iff.2 ⟨by simp, g.prime, g.ne, S'.kernel_char ι ▸ e ▸ (g.isGood ι).induce.le⟩⟩
  have := congrFun e 1
  simp only [induce_apply, mul_one, inv_mul_cancel, ← (S.isChar ι).cast_dim, ← (S'.isChar ι).cast_dim, System.dim_char, Finset.sum_const,
    card_reps (relIndex_ne_zero k.fixingSubgroup ⊤), Subgroup.relIndex_top_right, nsmul_eq_mul] at this
  exact_mod_cast this

theorem pure [Relations] [Cancellation ℓ] {S : System k ℓ} (m : u ∈ pieces k.fixingSubgroup (S.char ι)) :
    ∃ w, ∀ p σ (j : ℕ), S.Good p → IsFrobMod p σ → σ ^ j ∈ k.fixingSubgroup → ∀ z ∈ eigen u (σ ^ j), ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ = radius p w ^ j := by
  obtain ⟨S', e, -, good⟩ := exists_induced S ι
  have i := isIrr_of_mem m
  obtain ⟨v, a, b⟩ := Multiset.mem_bind.1 ((i.isChar.induce le_top).pieces_restrict (H := k.fixingSubgroup) le_top ▸ i.mem_restrict_induce le_top)
  obtain ⟨w, h⟩ := pure_rational (S := S') (ι := ι) (u := v) (by rw [e, (S.isChar ι).pieces_induce le_top]; exact Multiset.mem_bind.2 ⟨u, m, a⟩)
  refine ⟨w, fun p σ j g f l z e τ => ?_⟩
  have c := (isIrr_of_mem a).isChar
  have := mem_eigen (c.restrict le_top) b l e
  rw [eigen_congr (v := v) (τ := σ ^ j) fun n => by simp [pow_mem l n], c.eigen_pow trivial] at this
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 this
  rw [map_pow, norm_pow, h p σ (good g) f y hy]

end GaussianFoundations.SlidingFunctions.Rankin
