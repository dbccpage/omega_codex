import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Dimension
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Connected

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Packets Filter Topology Set Matrix
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ℓ : ℕ} [Fact ℓ.Prime]
  {k : IntermediateField ℚ Qbar} [NumberField k] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} [Calculus] [IntegerFacts] [Weights]

variable (S ι) in
theorem Packets.exists_neat_div_norm_mem : ∃ N ≤ k.fixingSubgroup, IsOpen (N : Set GalQ) ∧ ∀ᶠ z in cofiniteFrobeniusFilter T, T.galois z ∈ N → ∃ B : Submonoid ℂ, HasNoRootOfUnityRatio B ∧
    ∀ a ∈ eigen (S.char ι) (T.galois z), a ≠ 0 ∧ a / ‖a‖ ∈ B := by
  have cyc := (IsSystem.unit (ι := ι) k.fixingSubgroup_isOpen).twist 1
  obtain ⟨N, le, o, -, A, neat, small⟩ := exists_neat_open_subgroup ((S.isSystem ι).add cyc)
  refine ⟨N, le, o, eventually_frobs.2 ((Rankin.eventually_good S).mono fun p good z cls m => ?_)⟩
  have frob := isFrobMod_of_inClass cls
  have small := small _ m
  simp only [(S.isChar ι).eigen_add (le m) cyc.isChar, Multiset.mem_add] at small
  obtain ⟨B, neat, mem⟩ := div_norm_mem_of_neat neat p.2 (small _ (.inr (by
    rw [eigen_eq (s := {(p : ℂ)}) fun j => by
      rw [Pi.mul_apply, map_pow]; simp [pow_mem (le m), Operations.cyclo_frob p.2 good.ne frob]]
    simp)))
  refine ⟨B, neat, fun a e => ⟨((S.isChar ι).mem_eigen_dual (le m) e).1, ?_⟩⟩
  obtain ⟨u, i, f⟩ := Multiset.mem_bind.1 ((S.isChar ι).eigen_eq_bind (le m) ▸ e)
  obtain ⟨w, pos, wt⟩ := PureMotives.exists_weight ⟨_, S.isSystem ι, i⟩
  lift w to ℕ using pos
  rw [← pow_one (T.galois z)] at e f
  have j := pow_mem (le m) 1
  exact mem a (fun τ => small _ (.inl (by simpa using Rankin.map_mem_eigen good frob j e τ))) (Rankin.isIntegral_eigen good frob j e) w
    (by simp [PureSystem.norm_eigen i wt good frob j a f, radius_sq])

variable [Relations] [Earlier T]

theorem Packets.connected {w : Motive S ι → ℤ} {π : ∀ U : Motive S ι, T.above k →ₜ* unitaryGroup (Fin U.d) ℂ} (h : ∀ U, T.Realises U (w U) (π U)) :
    ∃ N : Subgroup GalQ, IsOpen (N : Set GalQ) ∧ N ≤ k.fixingSubgroup ∧ IsPreconnected ((fun g U => π U g) '' {g | T.galois g.1 ∈ N}) := by
  obtain ⟨N, le, o, neat⟩ := exists_neat_div_norm_mem T S ι
  choose ψ part tr using fun U => partner_of_realises (h U)
  have wt (U) := PureSystem.hasWeight_iff.1 (h U).weight
  have agree : ∀ᶠ z in cofiniteFrobeniusFilter T, ∀ U (j : ℕ), U.char (T.galois (z ^ j)) = size (w U) (z ^ j) * ψ U (z ^ j) := by
    choose U eq using fun u : parts k.fixingSubgroup (S.char ι) => Links.mem_pieces.1 (mem_parts.1 u.2)
    filter_upwards [eventually_all.2 fun u => (part (U u)).agrees] with z all V
    obtain ⟨U, e, h⟩ : ∃ U : Motive S ι, U.char = V.char ∧ ∀ j : ℕ, U.char (T.galois (z ^ j)) = size (w U) (z ^ j) * ψ U (z ^ j) :=
      ⟨_, eq ⟨_, mem_parts.2 V.char_mem⟩, all _⟩
    have same := (e ▸ wt U).unique (wt V) V.isMotive.isIrr
    have other := (part U).agrees
    rw [e, same] at h other
    rwa [other.unique (part V).agrees (part U).periodic (part V).periodic] at h
  have : CompactSpace (T.above k) := isCompact_iff_compactSpace.1 <|
    Z.isCompact_ker.inter_right (Subgroup.isClosed_of_isOpen _ (isOpen_pre T k.fixingSubgroup_isOpen))
  let G := (pre T N).subgroupOf (T.above k)
  refine ⟨N, o, le, preconnected_of_powers (K := G.map (.pi fun U => (π U).toMonoidHom))
    (((Subgroup.isClosed_of_isOpen _ (isOpen_pre T o)).preimage continuous_subtype_val).isCompact.image (continuous_pi fun U => (π U).continuous)) ?_⟩
  rintro e pos _ ⟨g, m, rfl⟩
  obtain ⟨f, _, late, gal, lim⟩ := exists_approach_in T k.fixingSubgroup_isOpen ⟨g, g.2.2⟩
  have lim (U) := lim ((π U).comp (colour T k)) ⟨(h U).irreducible.1, fun V s => (h U).irreducible.2 V fun g => colour_coe T g ▸ s ⟨g, g.2.2⟩⟩
  rw [← colour_coe T g]
  refine isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.2 lim) (f := fun z U => π U (colour T k z)) ?_
  filter_upwards [late.eventually neat, late.eventually agree, gal (o.mem_nhds m),
    late.eventually (eventually_frobs.2 ((Rankin.eventually_good S).mono fun p good z cls => (⟨p, good, cls⟩ : ∃ p : Nat.Primes, S.Good p ∧ T.InClass p z)))]
    with z neat agree m ⟨p, good, cls⟩
  obtain ⟨B, neat, mem⟩ := neat m
  obtain ⟨f, _, lim⟩ := exists_roots neat ((eigen (S.char ι) (T.galois z)).finite_toSet.image fun a : ℂ => a / ‖a‖)
    (forall_mem_image.2 fun a i => ⟨(mem a i).2, by simp [(mem a i).1]⟩) pos
  refine mem_closure_of_tendsto (f := fun n => ((fun U => π U (colour T k z)) ^ n) ^ e) (b := f) (tendsto_pi_nhds.2 fun U => tendsto_powers_of_roots fun a i => lim a ?_)
    (.of_forall fun n => mem_image_of_mem _ (pow_mem (Subgroup.mem_map_of_mem _ (x := colour T k z) (show T.galois (Z.phase z) ∈ N by simpa using m)) n))
  rw [(part U).roots (tr U) (pos_of_inClass cls) (agree U) 1 _ ⟨_, z.2⟩ (by rw [pow_one]; rfl) (by rw [pow_one]; rfl), ← eigen_char] at i
  obtain ⟨a, j, rfl⟩ := Multiset.mem_map.1 i
  refine ⟨a, Rankin.mem_eigen (S.isChar ι) U.char_mem z.2 j, ?_⟩
  simp [PureSystem.norm_eigen U.char_mem (wt U) good (isFrobMod_of_inClass cls) (pow_mem (x := T.galois z) z.2 1) a (by simpa using j), radius]

instance Tower.hasPackets : HasPackets T where
  theorems := ⟨exists_realises T, fun S _ c _ pos basis => by
    obtain ⟨M, of, t, rfl, e⟩ := Links.exists_coefs_of_basis pos basis
    exact eq_of_heq e ▸ theorem2 T c of t IntermediateField.fixingSubgroup_bot⟩
  every := every_realises
  connected := Packets.connected T

end GaussianFoundations.SlidingFunctions
