import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Ideals
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Products

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open GaussianFoundations.Motives Filter Set Matrix MonoidAlgebra
open scoped Classical
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ r p : ℕ} [Fact ℓ.Prime] {H H' : Subgroup GalQ} {f f' : GalQ → ℚ_[ℓ]} {ι : ℚ_[ℓ] →+* ℂ}

def smalls : Subsemiring (GalQ → ℚ_[ℓ]) where
  carrier := {f | ∃ C : ℕ, ∀ᶠ p in usual, ∀ σ, IsFrobenius p σ → ∃ a : ℤ, f σ = a ∧ |a| ≤ p ^ C}
  zero_mem' := ⟨0, .of_forall fun _ _ _ => ⟨0, by simp⟩⟩
  one_mem' := ⟨0, .of_forall fun _ _ _ => ⟨1, by simp⟩⟩
  add_mem' := fun ⟨C, h⟩ ⟨C', k⟩ => ⟨C + C' + 1, by
    filter_upwards [h, k, usual_prime] with p h k q σ s
    obtain ⟨a, e, h⟩ := h σ s; obtain ⟨b, e', k⟩ := k σ s
    refine ⟨a + b, by simp [e, e'], ?_⟩
    grw [abs_add_le, h, k]; norm_cast
    grw [pow_succ, ← Nat.mul_le_mul_left _ q.two_le]; linarith [Nat.pow_le_pow_right q.pos (C.le_add_right C'), Nat.pow_le_pow_right q.pos (C'.le_add_left C)]⟩
  mul_mem' := fun ⟨C, h⟩ ⟨C', k⟩ => ⟨C + C', by
    filter_upwards [h, k] with p h k σ s
    obtain ⟨a, e, h⟩ := h σ s; obtain ⟨b, e', k⟩ := k σ s
    exact ⟨a * b, by simp [e, e'], by rw [abs_mul, pow_add]; gcongr⟩⟩

structure IsTrace (H : Subgroup GalQ) (f : GalQ → ℚ_[ℓ]) : Prop where
  isOpen : IsOpen (H : Set GalQ)
  isChar : IsChar H f
  continuous : Continuous f
  good : ∀ᶠ p : ℕ in atTop, p.Prime → IsGood ℓ f p
  small : f ∈ smalls

theorem inertia_le_kernel (c : Continuous f) : inertia p ≤ kernel f ↔ ∀ σ, InInertia p σ → σ ∈ kernel f := inertia_le <| by
  change IsClosed {τ | ∀ σ, f (σ * τ) = f σ}
  rw [ofPred_forall]; exact isClosed_iInter fun σ => isClosed_eq (by fun_prop) continuous_const

theorem mem_kernel_of_eq_one {ρ : H →* Matrix (Fin r) (Fin r) ℚ_[ℓ]} {g} (e : ρ g = 1) : g.1 ∈ kernel (char ρ) := fun σ => by
  simpa [e] using congrFun (shift_char ρ (.single g 1)) σ

theorem shift_along (a : ℚ_[ℓ][H]) : along ι (shift a f) = shift (mapRingHom H ι a) (along ι f) := by
  induction a using induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add, LinearMap.add_apply, h, k]
  | single => ext; simp

variable (ℓ) in
def cycloHom : GalQ →* ℚ_[ℓ] where
  toFun σ := (cyclotomicCharacter Qbar ℓ σ.toRingEquiv).1
  map_one' := by simp [show (1 : GalQ).toRingEquiv = 1 from rfl]
  map_mul' σ τ := by simp [show (σ * τ).toRingEquiv = σ.toRingEquiv * τ.toRingEquiv from rfl]

theorem continuous_cycloHom : Continuous (cycloHom ℓ) :=
  continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[ℓ])).comp (cyclotomicCharacter.continuous ℓ ℚ Qbar))

theorem isGood_cycloHom (q : p.Prime) (n : p ≠ ℓ) : IsGood ℓ (cycloHom ℓ) p := ⟨q, n, (inertia_le_kernel continuous_cycloHom).2 fun σ ⟨𝔓, _, m, h⟩ τ => by
  rw [map_mul, show cycloHom ℓ σ = (1 : ℕ) from congrArg Subtype.val (Raises.cyclo (by simpa [Raises]) q n m)]; simp⟩

theorem cycloHom_frob {σ} (q : p.Prime) (n : p ≠ ℓ) : IsFrobMod p σ → cycloHom ℓ σ = p := fun ⟨_, ⟨_, _, m, h⟩, i⟩ =>
  (eq_of_mem_kernel ((isGood_cycloHom q n).3 i)).trans (congrArg Subtype.val (Raises.cyclo h q n m))

namespace IsTrace

protected theorem unit (o : IsOpen (H : Set GalQ)) : IsTrace H (unit H : GalQ → ℚ_[ℓ]) := by
  refine ⟨o, isChar_unit, continuous_unit o, ?_, 0, .of_forall fun _ σ _ => ?_⟩
  · filter_upwards [inertia_le_of_isOpen o, eventually_ne_atTop ℓ] with p l n q
    simpa using IsGood.restrict (x := (1 : GalQ → ℚ_[ℓ])) ⟨q, n, fun _ _ _ => rfl⟩ (l q)
  · by_cases m : σ ∈ H; exacts [⟨1, by simp [m]⟩, ⟨0, by simp [m]⟩]

theorem mul (h : IsTrace H f) (k : IsTrace H' f') (l : H ≤ H') : IsTrace H (f * f') :=
  ⟨h.1, by simpa only [← mul_assoc, mul_comm f (unit H), h.2.unit_mul] using h.2.mul (k.2.restrict l), h.3.mul k.3,
    (h.4.and k.4).mono fun _ a q => (a.1 q).mul (a.2 q), mul_mem h.5 k.5⟩

theorem of_mem (h : IsTrace H f) (c : IsChar H f') (m : f' ∈ translates H f) (s : f' ∈ smalls) : IsTrace H f' :=
  ⟨h.1, c, continuous_of_mem_translates m h.3, h.4.mono fun _ g q => (g q).of_mem_translates m, s⟩

theorem small_conjugate (h : IsTrace H f) (g) : conjugate g f ∈ smalls :=
  h.5.imp fun _ h => h.mono fun _ h _ s => h _ (by simpa using s.conj g⁻¹)

end IsTrace

variable [Densities]

theorem isTrace_char (ρ : k.fixingSubgroup →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]) (u : ∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → ρ σ = 1)
    (s : ∃ β, SmallTraces ρ β) : IsTrace k.fixingSubgroup (char ρ.toMonoidHom) := by
  have c : Continuous (char ρ.toMonoidHom) := continuous_char k.fixingSubgroup_isOpen (map_continuous ρ)
  obtain ⟨β, C, s⟩ := s
  refine ⟨k.fixingSubgroup_isOpen, isChar_char _, c, ?_, ⌈β⌉₊ + 1, ?_⟩
  · filter_upwards [eventually_inertia_le k, eventually_ne_atTop ℓ, (eventually_all_finite u).2 fun 𝔭 _ => eventually_ne_atTop (primeOf 𝔭)] with p l n u q
    refine ⟨q, n, (inertia_le_kernel c).2 fun σ i => ?_⟩
    obtain ⟨𝔭, e, j⟩ := ideals.exists_inInertiaAt (σ := ⟨σ, l q i.mem⟩) q i
    exact mem_kernel_of_eq_one (not_not.1 (u 𝔭 · e.symm) _ j)
  · filter_upwards [Densities.densityOne_iff.1 s, usual_prime, usual_le_atTop (eventually_ge_atTop C).natCast_atTop] with p h q (b : C ≤ p) σ f
    by_cases m : σ ∈ k.fixingSubgroup
    · obtain ⟨𝔭, e, f⟩ := exists_degree_one q f m
      obtain ⟨a, t, l⟩ := h 𝔭 e _ f
      refine ⟨a, (char_of_mem _ m).trans t, Int.cast_le (R := ℝ).1 ?_⟩
      push_cast
      grw [l, e, b, pow_succ', ← Real.rpow_natCast, Real.rpow_le_rpow_of_exponent_le (mod_cast q.pos) (Nat.le_ceil β)]
    · exact ⟨0, by simp [char_of_notMem _ m]⟩

theorem _root_.GaussianFoundations.SlidingFunctions.System.isTrace (S : System k ℓ) : IsTrace k.fixingSubgroup S.f := isTrace_char S.ρ S.unramified S.small

def Tight.system {ρ : k.fixingSubgroup →* Matrix (Fin r) (Fin r) ℚ_[ℓ]} (t : Tight ρ) (h : IsTrace k.fixingSubgroup (char ρ)) : System k ℓ where
  r := r
  ρ := ⟨ρ, continuous_matrix fun i j => ((continuous_of_mem_translates (tight_iff.1 t (.single j i 1)) h.3).comp continuous_subtype_val).congr
    fun _ => by simp [trace_mul_single]⟩
  semisimple := isSemisimple_iff.2 t
  unramified := (tendsto_primeOf.eventually h.4).mono fun 𝔭 g _ i =>
    (mem_kernel_char (isSemisimple_iff.2 t)).1 ((g (Proof.residue 𝔭).1).3 (ideals.inInertiaAt_inInertia i).mem)
  small := let ⟨C, h⟩ := h.5; ⟨C, 1, Densities.densityOne_iff.2 <| h.mono fun p h 𝔭 e σ f =>
    (h σ (e ▸ isFrobenius_normOf f)).imp fun a h => ⟨(char_coe ρ σ).symm.trans h.1, by rw [one_mul, e]; exact_mod_cast h.2⟩⟩

theorem isSystem_iff {F} : IsSystem ι H F ↔ ∃ f, IsTrace H f ∧ along ι f = F := by
  refine ⟨fun ⟨k, _, S, e, h⟩ => ⟨_, e ▸ S.isTrace, h⟩, fun ⟨f, h, e⟩ => ?_⟩
  obtain ⟨k, _, rfl⟩ := exists_field h.1
  obtain ⟨_, ρ, t, rfl⟩ := h.2.exists_tight
  exact ⟨k, ‹_›, t.system h, rfl, e⟩

theorem IsTrace.part (h : IsTrace H f) (P : Finset (GalQ → ℂ)) (C : ℕ) {F} (e : ∑ u ∈ P, mult H (along ι f) u • u = F)
    (s : ∀ᶠ p in usual, ∀ σ, IsFrobenius p σ → ∃ a : ℤ, F σ = a ∧ |a| ≤ p ^ C) : ∃ x, IsTrace H x ∧ along ι x = F := by
  have c : IsChar H (along ι f) := h.2.map ι
  have t : F ∈ translates H (along ι f) := e ▸ sum_mem fun u _ =>
    (em _).elim (fun m => nsmul_mem (c.mem_translates m) _) fun m => by rw [mult_eq_zero.2 m, zero_smul]; exact zero_mem _
  obtain ⟨x, m, rfl⟩ : ∃ x ∈ translates H f, along ι x = F := by
    let _ := ι.toAlgebra
    obtain ⟨φ, i⟩ := (Algebra.linearMap ℚ_[ℓ] ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ι.injective)
    have m := (Submodule.span_eq _).le (comp_mem_span ((translates_along ι f).le t) φ)
    refine ⟨_, m, eq_of_adic (mem_adic (continuous_of_mem_translates m h.3)) (mem_adic_of_mem_translates (mem_adic h.3) t) (s.mono fun p s σ f => ?_)⟩
    obtain ⟨a, e, -⟩ := s σ f
    rw [along_apply, Function.comp_apply, e, ← map_intCast ι]; exact congrArg ι congr($i a)
  refine ⟨x, h.of_mem ?_ m ⟨C, by simpa only [along_apply, ← map_intCast ι, ι.injective.eq_iff] using s⟩, rfl⟩
  obtain ⟨a, rfl⟩ := mem_translates.1 m
  rw [shift_along] at e
  have cl u := Proof.exists_smul c (u := u) (e ▸ sum_mem fun u _ =>
    (em _).elim (fun m => nsmul_mem (isIrr_of_mem m).isChar.mem_classes _) fun m => by rw [mult_eq_zero.2 m, zero_smul]; exact zero_mem _)
  choose! z w using cl
  have i := linearIndepOn_iff'.1 (Characters.independent H) (parts H (along ι f)) (fun u => (z u - if u ∈ P then 1 else 0) * mult H (along ι f) u)
    (fun _ m => isIrr_of_mem (mem_parts.1 m)) <| by
      conv_rhs at e => rw [← c.sum_parts, map_sum, Finset.sum_congr rfl fun u m => by rw [map_nsmul, w u (mem_parts.1 m), smul_comm]]
      simp only [mul_smul, sub_smul, Nat.cast_smul_eq_nsmul, id, Finset.sum_sub_distrib, ← e, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, sub_eq_zero]
      exact .symm <| Finset.sum_subset Finset.inter_subset_right fun u m n => by rw [mult_eq_zero.2 (by simpa [m] using n), zero_smul]
  obtain ⟨_, ρ, tight, rfl⟩ := h.2.exists_tight
  have k (b : ℚ_[ℓ][H]) : alg ρ a * alg ρ b * alg ρ a = alg ρ b * alg ρ a := by
    simp only [← map_mul]
    rw [← sub_eq_zero, ← map_sub]
    refine tight _ (ι.injective.comp_left (?_ : along ι _ = along ι 0))
    rw [← shift_char, shift_along, ← c.sum_parts, map_sum, map_zero]
    refine Finset.sum_eq_zero fun u m => ?_
    specialize i u m; rw [mem_parts] at m
    rw [map_nsmul]
    simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, w u m, map_smul,
      (isIrr_of_mem m).isChar.shift_eq_smul (w u m) (mem_translates.2 ⟨_, rfl⟩)]
    rw [sub_eq_zero.1 ((mul_eq_zero.1 i).resolve_right (mod_cast (mult_pos.2 m).ne'))]
    split_ifs <;> simp
  obtain ⟨d, π, e, -⟩ := exists_corner ρ (P := alg ρ a) (by simpa using k 1) fun g g' => by
    simpa [mul_assoc] using congrArg (alg ρ a * ρ g * ·) (k (.single g' 1))
  exact ⟨d, π, e.trans (shift_char ..).symm⟩

instance operations : Operations ι where
  zero o := isSystem_iff.2 ⟨0, (IsTrace.unit o).of_mem .zero (zero_mem _) (zero_mem _), map_zero _⟩
  one := isSystem_iff.2 ⟨_, .unit (H := ⊤) isOpen_univ, by ext; simp⟩
  cyclo := isSystem_iff.2 ⟨cycloHom ℓ, ⟨isOpen_univ, by simpa using isChar_hom (H := ⊤) (cycloHom ℓ), continuous_cycloHom,
    (eventually_ne_atTop ℓ).mono fun _ n q => isGood_cycloHom q n, 1,
    usual_of_eventually ((eventually_ne_atTop ℓ).mono fun p n q _ f => ⟨p, by simp [cycloHom_frob q n f.mod]⟩)⟩, rfl⟩
  add := by
    simp only [isSystem_iff]; rintro H _ _ ⟨f, h, rfl⟩ ⟨f', k, rfl⟩
    exact ⟨_, ⟨h.1, h.2.add k.2, h.3.add k.3, (h.4.and k.4).mono fun _ a q => (a.1 q).add (a.2 q), add_mem h.5 k.5⟩, map_add ..⟩
  mul := by simp only [isSystem_iff]; rintro H _ _ ⟨f, h, rfl⟩ ⟨f', k, rfl⟩; exact ⟨_, h.mul k le_rfl, by ext; simp⟩
  restrict := by simp only [isSystem_iff]; rintro H H' _ ⟨f, h, rfl⟩ l o; exact ⟨_, (IsTrace.unit o).mul h l, by ext σ; by_cases m : σ ∈ H <;> simp [m]⟩
  conjugate := by
    simp only [isSystem_iff]; rintro H H' _ ⟨f, h, rfl⟩ g e
    exact ⟨_, ⟨(Set.ext e : (H' : Set GalQ) = (g⁻¹ * · * g) ⁻¹' H) ▸ h.1.preimage (by fun_prop), h.2.conjugate e, h.3.comp (by fun_prop),
      h.4.mono fun _ a q => (a q).conjugate g, h.small_conjugate g⟩, rfl⟩
  induce := by
    simp only [isSystem_iff]; rintro H H' _ ⟨f, h, rfl⟩ l
    have := finiteIndex_of_isOpen h.1; have := h.3
    exact ⟨_, ⟨Subgroup.isOpen_mono l h.1, h.2.induce l, .congr (by fun_prop) fun _ => induce_apply.symm, h.4.mono fun _ a q => (a q).induce,
      sum_mem fun g _ => h.small_conjugate g⟩, by ext; simp [induce_apply]⟩
  part := by simp only [isSystem_iff]; rintro H _ ⟨f, h, rfl⟩ P C s; exact h.part P C rfl (by simpa using s)
  small := by simp only [isSystem_iff]; rintro H _ ⟨f, h, rfl⟩; simpa only [along_apply, ← map_intCast ι, ι.injective.eq_iff] using! h.5
  isGood_cyclo q n := (isGood_cycloHom q n).comp ι
  cyclo_frob q n f := (congrArg ι (cycloHom_frob q n f)).trans (map_natCast ..)

end GaussianFoundations.SlidingFunctions.Systems
