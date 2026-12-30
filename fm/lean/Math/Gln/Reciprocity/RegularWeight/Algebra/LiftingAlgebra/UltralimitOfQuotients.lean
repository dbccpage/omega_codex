import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.CompletedTensorFlatness
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Reciprocity.RegularWeight.Lattices.IntegralStructures.LatticesOverPID
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Filter FramedDeformation.UltrafilterLimit

namespace FramedDeformation.UltralimitOfQuotients
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def ultrafilterNullIdeal₃ (U : Ultrafilter ℕ) (Rn : ℕ → CompleteNoetherianLocalAlgebra E) : Ideal (∀ n, (Rn n).R) where
  carrier := {y | ∀ K, ∀ᶠ n in (U : Filter ℕ), y n ∈ maximalIdeal (Rn n).R ^ K}
  add_mem' := fun ha hb K => ((ha K).and (hb K)).mono fun _ h => add_mem h.1 h.2
  zero_mem' := fun _ => Eventually.of_forall fun _ => zero_mem _
  smul_mem' := fun c _ hy K => (hy K).mono fun n h => Ideal.mul_mem_left _ (c n) h

section
variable {U : Ultrafilter ℕ} {P : CompleteNoetherianLocalAlgebra E} {Rn : ℕ → CompleteNoetherianLocalAlgebra E} {π : ∀ n, P.R →ₐ[OE E] (Rn n).R}

theorem pi_mem (hs : ∀ n, Function.Surjective (π n)) (n K : ℕ) {x : P.R}
    (hx : x ∈ maximalIdeal P.R ^ K) : π n x ∈ maximalIdeal (Rn n).R ^ K := by
  rw [← pow_map (π n : P.R →+* (Rn n).R) (hs n) K]
  exact Ideal.mem_map_of_mem (π n : P.R →+* (Rn n).R) hx

theorem rel_ex (fd : FiniteDimensional ℚ_[l] E) (hs : ∀ n, Function.Surjective (π n))
    (y : ∀ n, (Rn n).R) : ∃ p : P.R, ∀ K, ∀ᶠ n in (U : Filter ℕ),
      y n - π n p ∈ maximalIdeal (Rn n).R ^ K := by
  obtain ⟨p, hp⟩ := exists_ultrafilter_adic_limit fd P U fun n => Function.surjInv (hs n) (y n)
  refine ⟨p, fun K => (hp K).mono fun n h => ?_⟩
  have := pi_mem hs n K h
  rw [map_sub, Function.surjInv_eq (hs n)] at this
  simpa using neg_mem this

theorem isULim_of (fd : FiniteDimensional ℚ_[l] E) (hs : ∀ n, Function.Surjective (π n)) (R : CompleteNoetherianLocalAlgebra E)
    (g : P.R →ₐ[OE E] R.R) (hg : Function.Surjective g)
    (hker : ∀ p, g p = 0 ↔ ∀ K, ∀ᶠ n in (U : Filter ℕ), π n p ∈ maximalIdeal (Rn n).R ^ K)
    (L : (∀ n, (Rn n).R) →ₐ[OE E] R.R)
    (hL : ∀ y p, (∀ K, ∀ᶠ n in (U : Filter ℕ), y n - π n p ∈ maximalIdeal (Rn n).R ^ K) → L y = g p) :
    IsULim U P Rn π R L := by
  refine ⟨hs, fun r => ?_, fun K y => ?_⟩
  · obtain ⟨p, rfl⟩ := hg r
    exact ⟨p, hL _ p fun K => Eventually.of_forall fun n => by simp⟩
  obtain ⟨p, hp⟩ := rel_ex (U := U) fd hs y
  rw [hL y p hp, ← pow_map (g : P.R →+* R.R) hg K]
  constructor
  · intro h
    obtain ⟨t, ht, e⟩ := (Ideal.mem_map_iff_of_surjective _ hg).1 h
    have h0 : g (p - t) = 0 := by
      rw [map_sub, sub_eq_zero]; exact e.symm
    filter_upwards [(hker _).1 h0 K, hp K] with n h1 h2
    have h3 := add_mem (add_mem h2 h1) (pi_mem hs n K ht)
    simpa using h3
  · intro h
    have hex : ∀ n, ∃ t ∈ maximalIdeal P.R ^ K, π n p ∈ maximalIdeal (Rn n).R ^ K → π n t = π n p :=
      fun n => by
        by_cases c : π n p ∈ maximalIdeal (Rn n).R ^ K
        · rw [← pow_map (π n : P.R →+* (Rn n).R) (hs n) K] at c
          obtain ⟨t, ht, e⟩ := (Ideal.mem_map_iff_of_surjective _ (hs n)).1 c
          exact ⟨t, ht, fun _ => e⟩
        · exact ⟨0, zero_mem _, fun h => absurd h c⟩
    choose t ht ht2 using hex
    obtain ⟨s, hs2⟩ := exists_ultrafilter_adic_limit fd P U t
    have hsK : s ∈ maximalIdeal P.R ^ K := by
      obtain ⟨n, hn⟩ := (hs2 K).exists
      simpa using add_mem hn (ht n)
    have h0 : g (p - s) = 0 := (hker _).2 fun J => by
      filter_upwards [hs2 J, h, hp K] with n h1 h2 h3
      have h4 : π n p ∈ maximalIdeal (Rn n).R ^ K := by
        have := sub_mem h2 h3
        simpa using this
      have h5 := neg_mem (pi_mem hs n J h1)
      rw [map_sub, ht2 n h4] at h5
      simpa using h5
    rw [map_sub, sub_eq_zero] at h0
    rw [h0]
    exact Ideal.mem_map_of_mem _ hsK

theorem exists_ultralimit₃ (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (P : CompleteNoetherianLocalAlgebra E) (Rn : ℕ → CompleteNoetherianLocalAlgebra E)
    (π : ∀ n, P.R →ₐ[OE E] (Rn n).R) (hs : ∀ n, Function.Surjective (π n)) :
    ∃ R L, IsULim U P Rn π R L := by
  let I := ultrafilterNullIdeal₃ U Rn
  let pm : P.R →ₐ[OE E] ∀ n, (Rn n).R := AlgHom.pi π
  let f : P.R →ₐ[OE E] (∀ n, (Rn n).R) ⧸ I := (Ideal.Quotient.mkₐ (OE E) I).comp pm
  have hmk : ∀ y p, (∀ K, ∀ᶠ n in (U : Filter ℕ), y n - π n p ∈ maximalIdeal (Rn n).R ^ K) →
      Ideal.Quotient.mk I y = f p := fun y p h => Ideal.Quotient.eq.2 h
  have hf : Function.Surjective f := fun z => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, hp⟩ := rel_ex (U := U) fd hs y
    exact ⟨p, (hmk y p hp).symm⟩
  have hmem : ∀ p, f p = 0 ↔ ∀ K, ∀ᶠ n in (U : Filter ℕ), π n p ∈ maximalIdeal (Rn n).R ^ K :=
    fun p => Ideal.Quotient.eq_zero_iff_mem (I := I) (a := pm p)
  have ha : RingHom.ker f ≤ maximalIdeal P.R := fun p hp => by
    obtain ⟨n, hn⟩ := ((hmem p).1 hp 1).exists
    rw [pow_one] at hn
    exact fun u => hn (u.map (π n))
  let R := quotientCompleteLocal P (RingHom.ker f) ha
  let g : P.R →ₐ[OE E] R.R := Ideal.Quotient.mkₐ (OE E) (RingHom.ker f)
  have hgz : ∀ p, g p = 0 ↔ f p = 0 := fun p => Ideal.Quotient.eq_zero_iff_mem
  have hg : Function.Surjective g := Ideal.Quotient.mkₐ_surjective (OE E) (RingHom.ker f)
  obtain ⟨w, hw⟩ := descend f g hf fun p h => (hgz p).2 h
  refine ⟨R, w.comp (Ideal.Quotient.mkₐ (OE E) I), isULim_of fd hs R g hg
    (fun p => (hgz p).trans (hmem p)) _ fun y p h => ?_⟩
  rw [← hw p, ← hmk y p h]; rfl

end

theorem level (fd : FiniteDimensional ℚ_[l] E) {U : Ultrafilter ℕ} {P : CompleteNoetherianLocalAlgebra E} {Rn : ℕ → CompleteNoetherianLocalAlgebra E}
    {π : ∀ n, P.R →ₐ[OE E] (Rn n).R} (hs : ∀ n, Function.Surjective (π n)) {R : CompleteNoetherianLocalAlgebra E}
    {L : (∀ n, (Rn n).R) →ₐ[OE E] R.R} (hL : IsULim U P Rn π R L) (K : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), ∀ p : P.R,
      L (fun n => π n p) ∈ maximalIdeal R.R ^ K ↔ π n p ∈ maximalIdeal (Rn n).R ^ K := by
  have := PolarisedDeformation.ca2.fin_pow fd P K
  let o := Function.surjInv (Ideal.Quotient.mk_surjective (I := maximalIdeal P.R ^ K))
  have ho : ∀ p, o (Ideal.Quotient.mk _ p) - p ∈ maximalIdeal P.R ^ K := fun p =>
    Ideal.Quotient.eq.1 (Function.surjInv_eq _ _)
  have h1 : ∀ᶠ n in (U : Filter ℕ), ∀ c : P.R ⧸ maximalIdeal P.R ^ K,
      L (fun n => π n (o c)) ∈ maximalIdeal R.R ^ K ↔ π n (o c) ∈ maximalIdeal (Rn n).R ^ K :=
    eventually_all.2 fun c => by
      by_cases h : L (fun n => π n (o c)) ∈ maximalIdeal R.R ^ K
      · exact ((hL.iff K _).1 h).mono fun n hn => iff_of_true h hn
      · have h2 := U.eventually_not.2 (fun h3 => h ((hL.iff K _).2 h3))
        exact h2.mono fun n hn => iff_of_false h hn
  refine h1.mono fun n hn p => ?_
  have h2 := hn (Ideal.Quotient.mk _ p)
  have h3 : (fun n => π n (o (Ideal.Quotient.mk _ p))) - (fun n => π n p) ∈
      {y | L y ∈ maximalIdeal R.R ^ K} := (hL.iff K _).2 (Eventually.of_forall fun n => by
    have := pi_mem hs n K (ho p)
    simpa using this)
  have h3' : L (fun n => π n (o (Ideal.Quotient.mk _ p))) - L (fun n => π n p) ∈ maximalIdeal R.R ^ K := by
    rw [← map_sub]; exact h3
  have h4 := pi_mem hs n K (ho p)
  rw [map_sub] at h4
  exact (mem_iff_sub _ h3').symm.trans (h2.trans (mem_iff_sub _ h4))

theorem descent (fd : FiniteDimensional ℚ_[l] E) {U : Ultrafilter ℕ} {P : CompleteNoetherianLocalAlgebra E} {Rn : ℕ → CompleteNoetherianLocalAlgebra E}
    {π : ∀ n, P.R →ₐ[OE E] (Rn n).R} {R : CompleteNoetherianLocalAlgebra E}
    {L : (∀ n, (Rn n).R) →ₐ[OE E] R.R} (hL : IsULim U P Rn π R L)
    (B : CompleteNoetherianLocalAlgebra E) (Y : Set (∀ n, (Rn n).R)) (v : (∀ n, (Rn n).R) → B.R)
    (h : ∀ K : ℕ, ∃ S ∈ U, ∃ φ : ∀ n ∈ S, (Rn n).R →ₐ[OE E] B.R ⧸ maximalIdeal B.R ^ (K + 1),
      ∀ y ∈ Y, ∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S, φ n h (y n) = Ideal.Quotient.mk _ (v y)) :
    ∃ ψ : R.R →ₐ[OE E] B.R, ∀ y ∈ Y, ψ (L y) = v y := by
  choose S hS φ hφ using h
  have nb : ((atTop : Filter ℕ).curry (U : Filter ℕ)).NeBot := by
    rw [← frequently_true_iff_neBot, frequently_curry_iff]
    simp
    exact inferInstance
  let W : Ultrafilter (ℕ × ℕ) := Ultrafilter.of ((atTop : Filter ℕ).curry (U : Filter ℕ))
  have hW : ∀ {p : ℕ × ℕ → Prop}, (∀ᶠ K in (atTop : Filter ℕ), ∀ᶠ n in (U : Filter ℕ), p (K, n)) →
      ∀ᶠ x in (W : Filter (ℕ × ℕ)), p x := fun h =>
    Ultrafilter.of_le ((atTop : Filter ℕ).curry (U : Filter ℕ)) (eventually_curry_iff.2 h)
  have hk : ∀ J, ∀ᶠ x in (W : Filter (ℕ × ℕ)), J ≤ x.1 + 1 := fun J =>
    hW ((eventually_ge_atTop J).mono fun K hK => Eventually.of_forall fun n => by
      change J ≤ K + 1; omega)
  have hg : ∀ᶠ x in (W : Filter (ℕ × ℕ)), x.2 ∈ S x.1 :=
    hW (Eventually.of_forall fun K => Ultrafilter.mem_coe.2 (hS K))
  obtain ⟨F, hF⟩ := limAlgW fd B W (fun x => x.1 + 1) hk (fun x => x.2 ∈ S x.1) hg
    (fun x h => (φ x.1 x.2 h).comp (Pi.evalAlgHom (OE E) (fun n => (Rn n).R) x.2))
  have := B.complete
  have hLs : Function.Surjective L := fun r => by
    obtain ⟨p, hp⟩ := hL.surj r
    exact ⟨_, hp⟩
  obtain ⟨ψ, hψ⟩ := descend L F hLs fun y hy => haus_eq (I := maximalIdeal B.R) fun J => by
    have h1 : ∀ K, ∀ᶠ n in (U : Filter ℕ), y n ∈ maximalIdeal (Rn n).R ^ K := fun K =>
      (hL.iff K y).1 (by rw [hy]; exact zero_mem _)
    have h2 : ∀ᶠ x in (W : Filter (ℕ × ℕ)), y x.2 ∈ maximalIdeal (Rn x.2).R ^ (x.1 + 1) :=
      hW (Eventually.of_forall fun K => h1 (K + 1))
    obtain ⟨x, h3, h4, h5⟩ := ((hF y J).and (h2.and hg)).exists
    simpa using h3 h5 0 (by rw [map_zero]; exact phi_pow B x.1 (φ x.1 x.2 h5) h4)
  refine ⟨ψ, fun y hy => ?_⟩
  rw [hψ]
  refine haus_eq (I := maximalIdeal B.R) fun J => ?_
  have h2 : ∀ᶠ x in (W : Filter (ℕ × ℕ)), ∀ h : x.2 ∈ S x.1,
      φ x.1 x.2 h (y x.2) = Ideal.Quotient.mk _ (v y) := hW (Eventually.of_forall fun K => hφ K y hy)
  obtain ⟨x, h3, h4, h5⟩ := ((hF y J).and (h2.and hg)).exists
  exact h3 h5 (v y) (h4 h5)

end FramedDeformation.UltralimitOfQuotients

namespace FramedDeformation
theorem uLimEx_holds : FramedDeformation.T.ULimEx := fun _ _ _ U P Rn π fd hs =>
  ⟨UltralimitOfQuotients.exists_ultralimit₃ fd U P Rn π hs, fun _ _ hL =>
    ⟨UltralimitOfQuotients.level fd hs hL, fun B Y v h => UltralimitOfQuotients.descent fd hL B Y v h⟩⟩
end FramedDeformation

end
section

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.PointMovingEquations
open FramedDeformation.UltralimitQuotients
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem natCast_prime_ne_zero_coeffIntegers : (l : OE E) ≠ 0 := fun h => l_ne (l := l) (by simpa using congrArg Subtype.val h)

theorem _root_.FramedDeformation.UltralimitQuotients.disc_holds : Disc := fun l _ E A u fd h => by
  have pts : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ∃ a : OPt A, a u = o := fun o ho => by
    obtain ⟨a, ⟨-, ha⟩, -⟩ := h.up (integersCompleteLocal E fd) (fun v => v.elim) (fun _ => o) fun _ => mem_lam.2 ho
    exact ⟨a, ha 0⟩
  refine ⟨?_, fun h0 => ?_, pts⟩
  · obtain ⟨s, ⟨-, hs⟩, -⟩ := h.up (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 1)) (fun v => v.elim) (fun i => MvPowerSeries.X i)
      fun i => ca2.X_mem fd i
    obtain ⟨t, ht⟩ := ca2.ps_ex (σ := Fin 1) A (fun _ => u) h.mem
    have e : AlgHom.comp t s = AlgHom.id _ _ := (h.up A (fun v => v.elim) (fun _ => u) h.mem).unique
      ⟨fun v => v.elim, fun i => (congrArg t (hs i)).trans (ht i)⟩ ⟨fun v => v.elim, fun _ => rfl⟩
    have : IsDomain (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 1)).R :=
      NoZeroDivisors.to_isDomain (MvPowerSeries (Fin 1) (OE E))
    exact Function.Injective.isDomain (α := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 1)).R) s
      (Function.LeftInverse.injective (g := t) fun a => AlgHom.congr_fun e a)
  · obtain ⟨a, -⟩ := pts 0 (by simp)
    exact natCast_prime_ne_zero_coeffIntegers (E := E) (by simpa using congrArg a h0)

section
variable {ϖ : OE E} {B B' : Type} [CommRing B] [Algebra (OE E) B] [CommRing B'] [Algebra (OE E) B']
theorem map_mem_spanAlgebraMapPow (h : B →ₐ[OE E] B') {k : ℕ} {z : B} (hz : z ∈ spanAlgebraMapPow ϖ k B) : h z ∈ spanAlgebraMapPow ϖ k B' := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hz
  exact Ideal.mem_span_singleton.2 ⟨h c, by simp⟩
theorem spanAlgebraMapPow_antitone₃ {k m : ℕ} (h : k ≤ m) {z : B} (hz : z ∈ spanAlgebraMapPow ϖ m B) : z ∈ spanAlgebraMapPow ϖ k B :=
  Ideal.mem_span_singleton.2 ((pow_dvd_pow _ h).trans (Ideal.mem_span_singleton.1 hz))
variable {S A : Type} [CommRing S] [Algebra (OE E) S] [CommRing A] [Algebra (OE E) A] {k N : ℕ}
  {xb : S →ₐ[OE E] A ⧸ spanAlgebraMapPow ϖ N A} {ψ : S →ₐ[OE E] B} {e : A →ₐ[OE E] B}
theorem near_map (h : B →ₐ[OE E] B') (H : Near ϖ k N xb ψ e) :
    Near ϖ k N xb (h.comp ψ) (h.comp e) := fun s a hs => by
  simpa using map_mem_spanAlgebraMapPow h (H s a hs)
theorem near_mono {m : ℕ} (h : m ≤ k) (H : Near ϖ k N xb ψ e) : Near ϖ m N xb ψ e :=
  fun s a hs => spanAlgebraMapPow_antitone₃ h (H s a hs)
theorem mulVec_map {m n : ℕ} (h : B →ₐ[OE E] B') (M : Matrix (Fin m) (Fin n) A) (v : Fin n → B) :
    M.map (h.comp e) *ᵥ (fun j => h (v j)) = fun i => h ((M.map e *ᵥ v) i) := by
  funext i
  simp [Matrix.mulVec, dotProduct]
theorem mulVec_mem_spanAlgebraMapPow {m n : ℕ} (M : Matrix (Fin m) (Fin n) B) {v : Fin n → B}
    (hv : ∀ j, v j ∈ spanAlgebraMapPow ϖ k B) (i : Fin m) : (M *ᵥ v) i ∈ spanAlgebraMapPow ϖ k B := by
  simp only [Matrix.mulVec, dotProduct]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hv j)
end

variable {ϖ : OE E} {b N d G : ℕ} {R₀ R A : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} {Q : Pres f}
  {xb : R.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} (K : Cht ϖ b N G Q A xb)

theorem eqn_map {B B' : Type} [CommRing B] [Algebra (OE E) B] [CommRing B'] [Algebra (OE E) B']
    (h : B →ₐ[OE E] B') {ψ : Q.S.P.R →ₐ[OE E] B} {e : A.R →ₐ[OE E] B} {X : Fin Q.n → B}
    (H : K.Eqn ψ e X) : K.Eqn (h.comp ψ) (h.comp e) fun i => h (X i) := by
  refine ⟨near_map h H.1, ?_⟩
  rw [← H.2]
  funext i
  simp [Cht.projectedCoordinate, Matrix.mulVec, dotProduct]

theorem idem_vec {B : Type} [CommRing B] [Algebra (OE E) B] (e : A.R →ₐ[OE E] B) (z : Fin Q.n → B) :
    K.Pj.map e *ᵥ (K.Pj.map e *ᵥ z) = (algebraMap _ B ϖ ^ b) • (K.Pj.map e *ᵥ z) := by
  have : K.Pj.map e * K.Pj.map e = (algebraMap _ B ϖ ^ b) • K.Pj.map e := by
    have h := congrArg (fun M => M.map (e : A.R →+* B)) K.idem
    simp only [Matrix.map_mul] at h
    refine h.trans ?_
    ext i j
    simp
  rw [Matrix.mulVec_mulVec, this, Matrix.smul_mulVec]

theorem eq_of_chart_equation (hF : Fix) (fd : FiniteDimensional ℚ_[l] E) (hϖ : Unif ϖ) (hN : 3 * b + 1 ≤ N)
    {ψ ψ' : OPt Q.S.P} {a : OPt A} {X : Fin Q.n → OE E} (h0 : ψ.comp Q.S.ι = ψ'.comp Q.S.ι)
    (h1 : Near ϖ (3 * b + 1) N (xb.comp f) (ψ.comp Q.S.ι) a) (hX : ∀ i, X i ∈ spanAlgebraMapPow ϖ (3 * b + 1) (OE E))
    (H : K.Eqn ψ a X) (H' : K.Eqn ψ' a X) : ψ = ψ' :=
  (hF l E ϖ b N G R₀ R A f Q xb K (integersCompleteLocal E fd) (ψ.comp Q.S.ι) a X fd hϖ hN
    (inferInstanceAs (IsDomain (OE E))) natCast_prime_ne_zero_coeffIntegers h1 hX).unique ⟨rfl, H⟩ ⟨h0.symm, H'⟩

theorem comp_f {C : Type} [CommRing C] [Algebra (OE E) C] (ξ : R.R →ₐ[OE E] C) :
    (ξ.comp Q.g).comp Q.S.ι = ξ.comp f := by rw [AlgHom.comp_assoc, Q.comp]

theorem move (hF : Fix) (hM : Family) (fd : FiniteDimensional ℚ_[l] E) (hϖ : Unif ϖ)
    (hN : 3 * b + 1 ≤ N) {J : Ideal R₀.R} {𝔮 : Ideal R.R} (hq : 𝔮.IsPrime) (hJ : J.map f ≤ 𝔮)
    (hd : (d + G + 1 : ℕ) ≤ quotientKrullDim R 𝔮) (B : CompleteNoetherianLocalAlgebra E) (dom : IsDomain B.R) (hl : (l : B.R) ≠ 0)
    (φ : R₀.R →ₐ[OE E] B.R) (e : A.R →ₐ[OE E] B.R) (X : Fin Q.n → B.R) (hJφ : J ≤ RingHom.ker φ)
    (hφ : Near ϖ (3 * b + 1) N (xb.comp f) φ e) (hX : ∀ i, X i ∈ spanAlgebraMapPow ϖ (3 * b + 1) B.R)
    (hP : K.Pj.map e *ᵥ X = (algebraMap _ B.R ϖ ^ b) • X) (b₀ b₁ : OPt B) (ξ : OPt R)
    (h1 : ξ.comp f = b₀.comp φ) (h2 : K.Eqn (ξ.comp Q.g) (b₀.comp e) fun i => b₀ (X i))
    (h3 : 𝔮 ≤ RingHom.ker ξ) (h4 : TanLe J d (ξ.comp f)) :
    ∃ ξ' : OPt R, ξ'.comp f = b₁.comp φ ∧ K.Eqn (ξ'.comp Q.g) (b₁.comp e) (fun i => b₁ (X i)) ∧
      𝔮 ≤ RingHom.ker ξ' := by
  obtain ⟨ψ, ⟨hψ, H⟩, -⟩ := hF l E ϖ b N G R₀ R A f Q xb K B φ e X fd hϖ hN dom hl hφ hX
  have e0 : b₀.comp ψ = ξ.comp Q.g := eq_of_chart_equation K hF fd hϖ hN
    (by rw [comp_f, h1, AlgHom.comp_assoc, hψ])
    (by rw [AlgHom.comp_assoc, hψ]; exact near_map b₀ hφ) (fun i => map_mem_spanAlgebraMapPow b₀ (hX i))
    (eqn_map K b₀ H) h2
  have key := hM l E ϖ b N d G R₀ R A f Q xb K J 𝔮 B ψ e X b₀ ξ fd hϖ dom H hP (hψ ▸ hJφ) e0 h4 hq
    hJ h3 hd
  let ξ' : OPt R := AlgHom.liftOfSurjective Q.g Q.surj (b₁.comp ψ) fun p hp => by
    have : ψ p = 0 := key p (by rw [show Q.g p = 0 from hp]; exact zero_mem _)
    simp [this]
  have e1 : ∀ p, ξ' (Q.g p) = b₁ (ψ p) := fun p => AlgHom.liftOfSurjective_apply ..
  have e2 : ξ'.comp Q.g = b₁.comp ψ := AlgHom.ext e1
  refine ⟨ξ', by rw [← comp_f (Q := Q), e2, AlgHom.comp_assoc, hψ], e2 ▸ eqn_map K b₁ H,
    fun r hr => ?_⟩
  obtain ⟨p, rfl⟩ := Q.surj r
  rw [RingHom.mem_ker, e1, key p hr, map_zero]

theorem eqn_self {ξ : OPt R} {a : OPt A} (h : Near ϖ (2 * b + 1) N xb ξ a) :
    K.Eqn (ξ.comp Q.g) a (K.projectedCoordinate (ξ.comp Q.g) a) := by
  refine ⟨fun s c hs => h _ c hs, ?_⟩
  have : (fun k => (ξ.comp Q.g) (Q.F k)) = 0 := funext fun k => by
    have : Q.g (Q.F k) = 0 := by
      have : Q.F k ∈ RingHom.ker Q.g := Q.ker ▸ Ideal.subset_span ⟨k, rfl⟩
      exact this
    simp [this]
  rw [this, Matrix.mulVec_zero, zero_add]

end FramedDeformation.PointMovingEquations
end
end
section

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.PropagationAssembly
open FramedDeformation.UltralimitQuotients FramedDeformation.PointMovingEquations
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem comp_of {B S : Type} [CommRing B] [Algebra (OE E) B] [CommRing S] [Algebra (OE E) S]
    (b : B →ₐ[OE E] OE E) (y : S →ₐ[OE E] OE E) : b.comp ((Algebra.ofId (OE E) B).comp y) = y :=
  AlgHom.ext fun s => b.commutes (y s)

theorem abstract_lifting_theorem_of_chart (hS : SerEx) (hC : ExistsChart) (hF : Fix) (hM : Family) : T.LiftingAlongPath := by
  intro l _ E ϖ b c N d G R₀ R A u J f Λ _ _ _ x j ξ₀ ξ₁ a₀ a₁ 𝔮 fd hϖ hc hcN hN hu hQ hx ht hch hq hJ
    h0 hd
  obtain ⟨dom, hl, pts⟩ := disc_holds l E A u fd hu
  obtain ⟨Q⟩ := (hS l E fd).2 R₀ R f
  obtain ⟨K⟩ := hC l E ϖ b N G R₀ R A f Q Λ x j fd hϖ hN dom hl hQ
  have n0 : Near ϖ N N (j.comp x) ξ₀ a₀ := fun r a h => (hx r a h).1
  have n1 : Near ϖ N N (j.comp x) ξ₁ a₁ := fun r a h => (hx r a h).2
  let z₀ : Fin Q.n → OE E := fun i => (ξ₀.comp Q.g) (Q.S.Y i) - a₀ (K.Yu i)
  let z₁ : Fin Q.n → OE E := fun i => (ξ₁.comp Q.g) (Q.S.Y i) - a₁ (K.Yu i)
  have hz₀ : ∀ i, z₀ i ∈ spanAlgebraMapPow ϖ N (OE E) := fun i => n0 _ _ (K.hY i)
  have hz₁ : ∀ i, z₁ i ∈ spanAlgebraMapPow ϖ N (OE E) := fun i => n1 _ _ (K.hY i)
  let Inv : OPt R₀ × OPt A → Prop := fun y => ∃ ξ : OPt R, ξ.comp f = y.1 ∧
    K.Eqn (ξ.comp Q.g) y.2 (K.Pj.map y.2 *ᵥ z₁) ∧ 𝔮 ≤ RingHom.ker ξ
  have start : Inv (ξ₀.comp f, a₀) := by
    have : ∀ i, ∃ t ∈ spanAlgebraMapPow ϖ (3 * b + 1) (OE E), z₁ i = z₀ i + ϖ * t := fun i => by
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1
        (spanAlgebraMapPow_antitone₃ (show 3 * b + 1 + 1 ≤ N by omega) (sub_mem (hz₁ i) (hz₀ i)))
      refine ⟨ϖ ^ (3 * b + 1) * t, Ideal.mem_span_singleton.2 ⟨t, rfl⟩, ?_⟩
      rw [← sub_eq_iff_eq_add', ht, Algebra.algebraMap_self, RingHom.id_apply]; ring
    choose t ht1 ht2 using this
    obtain ⟨b₀, hb₀⟩ := pts 0 (by simp)
    obtain ⟨b₁, hb₁⟩ := pts ϖ hϖ.1
    let o := Algebra.ofId (OE E) A.R
    have ho : ∀ (y : OPt A) s, y (o s) = s := fun y s => y.commutes s
    have hm : ∀ y : OPt A, (fun i => y ((K.Pj.map (o.comp a₀) *ᵥ fun i => o (z₀ i) + u * o (t i)) i)) =
        K.Pj.map a₀ *ᵥ fun i => z₀ i + y u * t i := fun y => by
      rw [← mulVec_map y, comp_of]
      simp only [map_add, map_mul, ho]
    obtain ⟨ξ, e1, e2, e3⟩ := move K hF hM fd hϖ (by omega) hq hJ hd A dom hl (o.comp (ξ₀.comp f))
      (o.comp a₀) (K.Pj.map (o.comp a₀) *ᵥ fun i => o (z₀ i) + u * o (t i))
      (fun r hr => by
        have : ξ₀ (f r) = 0 := h0 (hJ (Ideal.mem_map_of_mem _ hr))
        simp [this])
      (near_map o fun r a h => spanAlgebraMapPow_antitone₃ (by omega) (n0 (f r) a h))
      (mulVec_mem_spanAlgebraMapPow _ fun i => add_mem (map_mem_spanAlgebraMapPow o (spanAlgebraMapPow_antitone₃ (by omega) (hz₀ i)))
        (Ideal.mul_mem_left _ _ (map_mem_spanAlgebraMapPow o (ht1 i))))
      (idem_vec K _ _) b₀ b₁ ξ₀ (comp_of _ _).symm
      (by
        rw [hm, comp_of, hb₀]
        simp only [zero_mul, add_zero]
        exact eqn_self K (near_mono (by omega) n0)) h0 ht
    rw [hm, comp_of, hb₁] at e2
    rw [comp_of] at e1
    exact ⟨ξ, e1, by rw [show z₁ = _ from funext ht2]; exact e2, e3⟩
  have fin : ∀ y, Chain ϖ c N J d (j.comp (x.comp f)) (ξ₀.comp f, a₀) y → Inv y := fun y h => by
    induction h with
    | refl => exact start
    | tail _ h ih =>
      obtain ⟨h4, B, φ, e, b₀, b₁, domB, hlB, hJφ, hφ, p1, p2, p3, p4⟩ := h
      obtain ⟨ξ, e1, e2, e3⟩ := ih
      let o := Algebra.ofId (OE E) B.R
      have hm : ∀ y : OPt B, (fun i => y ((K.Pj.map e *ᵥ fun i => o (z₁ i)) i)) =
          K.Pj.map (y.comp e) *ᵥ z₁ := fun y => by
        rw [← mulVec_map y]
        congr 1
        exact funext fun i => y.commutes _
      obtain ⟨ξ', e1', e2', e3'⟩ := move K hF hM fd hϖ (by omega) hq hJ hd B domB hlB φ e
        (K.Pj.map e *ᵥ fun i => o (z₁ i)) hJφ (fun r a h => spanAlgebraMapPow_antitone₃ (by omega) (hφ r a h))
        (mulVec_mem_spanAlgebraMapPow _ fun i => map_mem_spanAlgebraMapPow o (spanAlgebraMapPow_antitone₃ (by omega) (hz₁ i))) (idem_vec K _ _) b₀ b₁ ξ
        (e1.trans p1.symm) (by rw [hm, p2]; exact e2) e3 (e1 ▸ h4)
      rw [hm, p4] at e2'
      exact ⟨ξ', e1'.trans p3, e2', e3'⟩
  obtain ⟨ξ, e1, e2, e3⟩ := fin _ hch
  have e4 : ξ.comp Q.g = ξ₁.comp Q.g := eq_of_chart_equation K hF fd hϖ (by omega)
    (by rw [comp_f, comp_f, e1]) (by
      rw [comp_f, e1]; exact fun r a h => spanAlgebraMapPow_antitone₃ (by omega) (n1 (f r) a h))
    (mulVec_mem_spanAlgebraMapPow _ fun i => spanAlgebraMapPow_antitone₃ (by omega) (hz₁ i)) e2 (eqn_self K (near_mono (by omega) n1))
  intro r hr
  obtain ⟨p, rfl⟩ := Q.surj r
  exact (AlgHom.congr_fun e4 p).symm.trans (e3 hr)

theorem primeDimensionBound_of_existsChart (hS : SerEx) (hC : ExistsChart) (hT : TangentSpaceOfQuotient) : T.PrimeDimensionBound := by
  intro l _ E ϖ b N d G R₀ R A u J f Λ _ _ _ x j ξ₀ a₀ 𝔮 fd hϖ hN hu hQ hx ht hq hJ h0
  obtain ⟨dom, hl, -⟩ := disc_holds l E A u fd hu
  obtain ⟨Q⟩ := (hS l E fd).2 R₀ R f
  obtain ⟨K⟩ := hC l E ϖ b N G R₀ R A f Q Λ x j fd hϖ hN dom hl hQ
  have h := hT l E ϖ b N d G R₀ R A f Q _ K J ξ₀ a₀ fd hϖ
    (fun r a h => spanAlgebraMapPow_antitone₃ (by omega) (hx _ a h)) (hJ.trans h0) ht
  have hp : ∀ I : Ideal R.R, I ≤ RingHom.ker ξ₀ → ξ₀.pt ∈ V R I := fun I hI r hr => by
    have : ξ₀ r = 0 := hI hr
    simp [OPt.pt, this]
  exact ⟨h, ((C.tanDim l E R (J.map f) ξ₀.pt (d + G) fd (hp _ (hJ.trans h0))).2.1 h 𝔮 hq hJ
    (hp _ h0)).1⟩

end FramedDeformation.PropagationAssembly
end
end
section

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.FamilyVanishing
open FramedDeformation.UltralimitQuotients FramedDeformation.PointMovingEquations
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ker_max {B : CompleteNoetherianLocalAlgebra E} (y : OPt B) {z : B.R} (h : y z = 0) : z ∈ maximalIdeal B.R :=
  le_maximalIdeal (RingHom.ker_ne_top y) h

theorem vanish {C : Type} [CommRing C] [Algebra (OE E) C] {n r : ℕ}
    (V : Matrix (Fin n) (Fin r) (OE E)) (L : Matrix (Fin r) (Fin n) (OE E)) (z : Fin n → C)
    (h : ∀ i, ∑ j, L i j • z j = 0) : (V * L).map (algebraMap _ C) *ᵥ z = 0 := by
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec]
  have : L.map (algebraMap _ C) *ᵥ z = 0 := funext fun i => by
    simpa [Matrix.mulVec, dotProduct, Algebra.smul_def] using h i
  rw [this, Matrix.mulVec_zero]

theorem family (h1 : T.SmoothPointLift) (hS : SerEx) (hJt : Jets) (hA : TanAdd) (hR : RelTan) (hG : Rigid) :
    Family := by
  intro l _ E ϖ b N d G R₀ R A f Q xb K J 𝔮 B ψ e X b₀ ξ fd hϖ dom H hP hJψ e0 ht hq hJ h0 hd p hp
  obtain ⟨r, hr, V, L, hVL⟩ := K.rank (b₀.comp e)
  obtain ⟨T⟩ := (hS l E fd).1 R₀ r
  have near : Near ϖ (2 * b + 1) N (xb.comp Q.g) (ξ.comp Q.g) (b₀.comp e) := e0 ▸ near_map b₀ H.1
  have e0' : ∀ s, b₀ (ψ s) = ξ (Q.g s) := AlgHom.congr_fun e0
  let κ : Fin r → Q.S.P.R := fun i => ∑ j, L i j • (Q.S.Y j - algebraMap _ _ (ξ (Q.g (Q.S.Y j))))
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := T.cop.up Q.S.P (fun _ => Q.S.ι) κ fun i =>
    ker_max (ξ.comp Q.g) (by simp [κ])
  have t1' : ∀ s, t (T.ι s) = Q.S.ι s := AlgHom.congr_fun (t1 ())
  have hf : ∀ s, Q.g (Q.S.ι s) = f s := AlgHom.congr_fun Q.comp
  have c1 : (Q.g.comp t).comp T.ι = f := AlgHom.ext fun s => by simp [t1', hf]
  have hI : (J.map T.ι).map (Q.g.comp t) ≤ J.map f := Ideal.map_le_iff_le_comap.2
    (Ideal.map_le_iff_le_comap.2 fun s hs => by
      simpa [t1', hf] using Ideal.mem_map_of_mem f hs)
  have tan : TanLe (J.map T.ι) (d + r) (ξ.comp (Q.g.comp t)) := hA l E R₀ r d T J _ fd
    (fun s hs => h0 (hJ (hI (Ideal.mem_map_of_mem _ hs)))) (by rw [AlgHom.comp_assoc, c1]; exact ht)
  have rel : ∀ δ ∈ Tan R (J.map f) ξ.pt, (∀ s, δ ((Q.g.comp t) s) = 0) → δ = 0 := fun δ hδ hz => by
    refine hR l E ϖ b N G R₀ R A f Q xb K _ ξ _ fd hϖ near δ hδ
      (fun s => by simpa [t1', hf] using hz (T.ι s)) ?_
    rw [hVL]
    refine vanish V L _ fun i => ?_
    have one : δ 1 = 0 := by simpa [t1', hf] using hz 1
    have := hz (T.Y i)
    rw [AlgHom.comp_apply, t2] at this
    simpa [κ, Algebra.algebraMap_eq_smul_one, one] using this
  by_contra hne
  obtain ⟨C, _, _, π, τ, hl, nil, hτ, hz⟩ := hJt l E B b₀ (ψ p) dom hne
  have hτ' : ∀ s, π (τ s) = (b₀ s : Ql l) := AlgHom.congr_fun hτ
  obtain ⟨k1, k2⟩ := h1 l E T.P R (J.map T.ι) (Q.g.comp t) ξ 𝔮 (J.map f) (d + r) fd hq hJ hI h0
    (le_trans (by exact_mod_cast (by omega : d + r + 1 ≤ d + G + 1)) hd) tan rel C π hl nil
  obtain ⟨χ, x1, x2, x3⟩ := k2 ((τ.comp ψ).comp t)
    (AlgHom.ext fun s => by simp [hτ', e0', OPt.pt, Algebra.ofId_apply]; rfl)
    (Ideal.map_le_iff_le_comap.2 fun s hs => by
      have : ψ (Q.S.ι s) = 0 := hJψ hs
      simp [t1', this])
  have x2' : ∀ s, χ (Q.g (t s)) = τ (ψ (t s)) := AlgHom.congr_fun x2
  have E2 := eqn_map K τ H
  have key : τ.comp ψ = χ.comp Q.g := by
    refine hG l E ϖ b N G R₀ R A f Q xb K C π (ξ.comp Q.g) (b₀.comp e) _ _ (τ.comp e)
      (fun i => τ (X i)) fd hϖ hl nil near
      (by rw [← AlgHom.comp_assoc, hτ, ← e0]; rfl) (by rw [← AlgHom.comp_assoc, x1]; rfl)
      (by rw [← AlgHom.comp_assoc, hτ]; rfl)
      (AlgHom.ext fun s => by simpa [t1'] using (x2' (T.ι s)).symm) E2.2 ?_ (fun k => ?_) ?_
    · rw [mulVec_map τ, hP]
      funext i
      simp
    · have : Q.F k ∈ RingHom.ker Q.g := Q.ker ▸ Ideal.subset_span ⟨k, rfl⟩
      rw [AlgHom.comp_apply, show Q.g (Q.F k) = 0 from this, map_zero]
    · rw [hVL]
      refine vanish V L _ fun i => ?_
      have := x2' (T.Y i)
      rw [t2] at this
      simp only [κ, map_sum, map_smul, map_sub, AlgHom.commutes, smul_sub, Finset.sum_sub_distrib,
        sub_left_inj] at this
      simp only [smul_sub, Finset.sum_sub_distrib, AlgHom.comp_apply, this, sub_self]
  exact hz ((AlgHom.congr_fun key p).trans (k1 χ x1 x3 hp))

end FramedDeformation.FamilyVanishing
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPolynomial

noncomputable section
namespace FramedDeformation.SmoothPointStatements

def Key : Prop := ∀ (K A : Type) [CommRing K] [IsDomain K] [Infinite K] [CommRing A] [IsNoetherianRing A]
  [Algebra K A] (P : Ideal A) (D n : ℕ) (x : Fin D → A), P.IsPrime →
  (∀ c : K, c ≠ 0 → algebraMap K A c ∉ P) → (D : ℕ∞) ≤ P.height → (∀ i, x i ∈ P) →
  (∀ p ∈ P, ∃ s ∉ P, s * p ∈ Ideal.span (Set.range x) ⊔ P ^ 2) →
  ∀ (F : MvPolynomial (Fin D) K) (s : A), s ∉ P → s * aeval x F ∈ P ^ n →
    ∀ d < n, homogeneousComponent d F = 0

def Gen : Prop := ∀ (K B : Type) [CommRing K] [CommRing B] [IsNoetherianRing B] [Algebra K B]
  (P N : Ideal B) (D n : ℕ) (y : Fin D → B), P.IsPrime → (∀ c : K, c ≠ 0 → algebraMap K B c ∉ P) →
  (∀ i, y i ∈ P) → P ^ n ≤ N → (∀ b, ∃ c : K, b - algebraMap K B c ∈ P) →
  (∀ p ∈ P, ∃ s ∉ P, s * p ∈ Ideal.span (Set.range y) ⊔ P ^ 2 ⊔ N) →
  ∀ b, ∃ s ∉ P, ∃ c : K, c ≠ 0 ∧ ∃ F : MvPolynomial (Fin D) K, s * (algebraMap K B c * b - aeval y F) ∈ N

def HighDegreeMemIdealPow : Prop := ∀ (K B : Type) [CommRing K] [CommRing B] [Algebra K B] (J : Ideal B) (D n : ℕ)
  (y : Fin D → B) (F : MvPolynomial (Fin D) K), (∀ i, y i ∈ J) →
  (∀ d < n, homogeneousComponent d F = 0) → aeval y F ∈ J ^ n

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def CotangentGeneratorsOfTangentBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (T : CompleteNoetherianLocalAlgebra E) (I : Ideal T.R) (z : OPt T) (D : ℕ),
  FiniteDimensional ℚ_[l] E → I ≤ RingHom.ker z → TanLe I D z →
  ∃ y : Fin D → T.R, (∀ i, y i ∈ RingHom.ker z) ∧ ∀ p ∈ RingHom.ker z, ∃ s ∉ RingHom.ker z,
    s * p ∈ Ideal.span (Set.range y) ⊔ RingHom.ker z ^ 2 ⊔ I

def CotangentMapLocallySurjective : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (T R : CompleteNoetherianLocalAlgebra E) (g : T.R →ₐ[OE E] R.R) (ξ : OPt R)
  (𝔞 : Ideal R.R), FiniteDimensional ℚ_[l] E → 𝔞 ≤ RingHom.ker ξ →
  (∀ δ ∈ Tan R 𝔞 ξ.pt, (∀ t, δ (g t) = 0) → δ = 0) →
  ∀ p ∈ RingHom.ker ξ, ∃ s ∉ RingHom.ker ξ,
    s * p ∈ (RingHom.ker (ξ.comp g)).map g ⊔ RingHom.ker ξ ^ 2 ⊔ 𝔞

def Alg : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (T R : CompleteNoetherianLocalAlgebra E) (I : Ideal T.R)
  (g : T.R →ₐ[OE E] R.R) (ξ : OPt R) (𝔮 𝔞 : Ideal R.R) (D n : ℕ), FiniteDimensional ℚ_[l] E →
  𝔮.IsPrime → 𝔞 ≤ 𝔮 → I.map g ≤ 𝔞 → 𝔮 ≤ RingHom.ker ξ →
  (D : ℕ∞) ≤ ((RingHom.ker ξ).map (Ideal.Quotient.mk 𝔮)).height → TanLe I D (ξ.comp g) →
  (∀ δ ∈ Tan R 𝔞 ξ.pt, (∀ t, δ (g t) = 0) → δ = 0) →
  (∀ r ∈ 𝔮, ∃ s ∉ RingHom.ker ξ, s * r ∈ 𝔞 ⊔ RingHom.ker ξ ^ n) ∧
  (∀ r : R.R, ∃ s ∉ RingHom.ker ξ, ∃ c : OE E, c ≠ 0 ∧ ∃ t : T.R,
     s * (algebraMap _ R.R c * r - g t) ∈ 𝔞 ⊔ RingHom.ker ξ ^ n) ∧
  (∀ t : T.R, ∀ s ∉ RingHom.ker ξ, s * g t ∈ 𝔞 ⊔ RingHom.ker ξ ^ n →
     ∃ s' ∉ RingHom.ker (ξ.comp g), s' * t ∈ I ⊔ RingHom.ker (ξ.comp g) ^ n)

end FramedDeformation.SmoothPointStatements
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.PointKernel
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ker_pt {A : CompleteNoetherianLocalAlgebra E} (ξ : OPt A) : RingHom.ker (OPt.pt ξ) = RingHom.ker ξ := by
  ext x; simp [RingHom.mem_ker, OPt.pt]

theorem pt_apply {A : CompleteNoetherianLocalAlgebra E} (ξ : OPt A) (x : A.R) : OPt.pt ξ x = algebraMap (OE E) (Ql l) (ξ x) := rfl

theorem exists_dvd_prime_pow {o : OE E} (ho : o ≠ 0) : ∃ k : ℕ, o ∣ (l : OE E) ^ k := by
  have h0 : (o : Ql l) ≠ 0 := fun h => ho (Subtype.ext h)
  have hpos : 0 < ‖(o : Ql l)‖ := norm_pos_iff.2 h0
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (norm_natCast_coefficientRing_lt_one (E := E))
  refine ⟨k, dvd_of_norm h0 ?_⟩
  have : (((l : OE E) ^ k : OE E) : Ql l) = ((l : OE E) : Ql l) ^ k := by push_cast; rfl
  rw [this, norm_pow]; exact hk.le

theorem unit_C {C : Type} [CommRing C] [Algebra (OE E) C] (π : C →ₐ[OE E] Ql l) (hl : IsUnit (l : C))
    (hnil : IsNilpotent (RingHom.ker π)) {x : C} {o : OE E} (ho : o ≠ 0)
    (hx : π x = algebraMap (OE E) (Ql l) o) : IsUnit x := by
  obtain ⟨k, o', hk⟩ := exists_dvd_prime_pow ho
  have hu : IsUnit (algebraMap (OE E) C o) := by
    have h1 : IsUnit (algebraMap (OE E) C ((l : OE E) ^ k)) := by simpa using hl.pow k
    rw [hk, map_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  have hn : IsNilpotent (x - algebraMap (OE E) C o) := by
    obtain ⟨n, hn⟩ := hnil
    refine ⟨n, ?_⟩
    have h2 : x - algebraMap (OE E) C o ∈ RingHom.ker π := by simp [RingHom.mem_ker, hx]
    have h3 := Ideal.pow_mem_pow h2 n
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h3; exact h3
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  simpa using this

theorem kill {A C F : Type} [CommRing A] [CommRing C] [FunLike F A C] [RingHomClass F A C] (ψ : F)
    (K : Ideal C) (P 𝔞 : Ideal A) (m : ℕ) (hK : K ^ m = ⊥) (hP : ∀ p ∈ P, ψ p ∈ K)
    (h𝔞 : ∀ a ∈ 𝔞, ψ a = 0) : ∀ x ∈ 𝔞 ⊔ P ^ m, ψ x = 0 := by
  have hPm : P.map ψ ≤ K := Ideal.map_le_iff_le_comap.2 fun p hp => hP p hp
  have : 𝔞 ⊔ P ^ m ≤ RingHom.ker (ψ : A →+* C) := by
    refine sup_le (fun a ha => h𝔞 a ha) fun x hx => ?_
    have h1 : ψ x ∈ (P.map ψ) ^ m := by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem ψ hx
    have h2 := Ideal.pow_right_mono hPm m h1
    rw [hK, Ideal.mem_bot] at h2; exact h2
  exact fun x hx => this hx

theorem inv_spec {C : Type} [CommRing C] [Algebra (OE E) C] (π : C →ₐ[OE E] Ql l) (hl : IsUnit (l : C))
    (hnil : IsNilpotent (RingHom.ker π)) {c : OE E} (hc : c ≠ 0) :
    Ring.inverse (algebraMap (OE E) C c) * algebraMap (OE E) C c = 1 :=
  Ring.inverse_mul_cancel _ (unit_C π hl hnil hc (by simp))

theorem lift_exists {T R : CompleteNoetherianLocalAlgebra E} (g : T.R →ₐ[OE E] R.R) (ξ : OPt R) (I : Ideal T.R) (𝔞 : Ideal R.R)
    (m : ℕ) (hm : m ≠ 0) (h𝔞ξ : 𝔞 ≤ RingHom.ker ξ)
    (h2 : ∀ r : R.R, ∃ s ∉ RingHom.ker ξ, ∃ c : OE E, c ≠ 0 ∧ ∃ t : T.R,
      s * (algebraMap _ R.R c * r - g t) ∈ 𝔞 ⊔ RingHom.ker ξ ^ m)
    (h3 : ∀ t : T.R, ∀ s ∉ RingHom.ker ξ, s * g t ∈ 𝔞 ⊔ RingHom.ker ξ ^ m →
      ∃ s' ∉ RingHom.ker (ξ.comp g), s' * t ∈ I ⊔ RingHom.ker (ξ.comp g) ^ m)
    {C : Type} [CommRing C] [Algebra (OE E) C] (π : C →ₐ[OE E] Ql l) (hl : IsUnit (l : C))
    (hnil : IsNilpotent (RingHom.ker π)) (hK : RingHom.ker π ^ m = ⊥) (φ : T.R →ₐ[OE E] C)
    (hφ : π.comp φ = OPt.pt (ξ.comp g)) (hIφ : I ≤ RingHom.ker φ) :
    ∃ ψ : R.R →ₐ[OE E] C, π.comp ψ = OPt.pt ξ ∧ ψ.comp g = φ ∧ 𝔞 ≤ RingHom.ker ψ := by
  have hP : (RingHom.ker ξ).IsPrime := RingHom.ker_isPrime _
  have hπφ : ∀ t, π (φ t) = algebraMap (OE E) (Ql l) (ξ (g t)) := fun t => by
    have := AlgHom.congr_fun hφ t; simpa [pt_apply] using this
  have hφN : ∀ x ∈ I ⊔ RingHom.ker (ξ.comp g) ^ m, φ x = 0 :=
    kill φ (RingHom.ker π) _ I m hK (fun p hp => by
      rw [RingHom.mem_ker] at hp ⊢; rw [hπφ]; simp only [AlgHom.comp_apply] at hp; simp [hp])
      (fun a ha => hIφ ha)
  have uφ : ∀ s ∉ RingHom.ker (ξ.comp g), IsUnit (φ s) := fun s hs =>
    unit_C π hl hnil (o := ξ (g s)) (fun h => hs (by simpa [RingHom.mem_ker] using h)) (hπφ s)
  have nP : ∀ s s', s ∉ RingHom.ker ξ → s' ∉ RingHom.ker ξ → s * s' ∉ RingHom.ker ξ :=
    fun s s' hs hs' hh => (hP.mem_or_mem hh).elim hs hs'
  have one_nP : (1 : R.R) ∉ RingHom.ker ξ := by simp [RingHom.mem_ker]
  choose sf hsf cf hcf tf htf using h2
  let ψf : R.R → C := fun r => Ring.inverse (algebraMap (OE E) C (cf r)) * φ (tf r)
  have spec : ∀ r s c t, s ∉ RingHom.ker ξ → c ≠ 0 →
      s * (algebraMap _ R.R c * r - g t) ∈ 𝔞 ⊔ RingHom.ker ξ ^ m →
      ψf r = Ring.inverse (algebraMap (OE E) C c) * φ t := by
    intro r s c t hs hc h
    have hmem : (s * sf r) * g (algebraMap _ T.R (cf r) * t - algebraMap _ T.R c * tf r) ∈
        𝔞 ⊔ RingHom.ker ξ ^ m := by
      have e : (s * sf r) * g (algebraMap _ T.R (cf r) * t - algebraMap _ T.R c * tf r) =
          s * algebraMap _ R.R c * (sf r * (algebraMap _ R.R (cf r) * r - g (tf r))) -
          sf r * algebraMap _ R.R (cf r) * (s * (algebraMap _ R.R c * r - g t)) := by
        simp only [map_sub, map_mul, AlgHom.commutes]; ring
      rw [e]; exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (htf r)) (Ideal.mul_mem_left _ _ h)
    obtain ⟨s', hs', h'⟩ := h3 _ (s * sf r) (nP _ _ hs (hsf r)) hmem
    have h0 := hφN _ h'
    simp only [map_mul, map_sub, AlgHom.commutes] at h0
    have hb := (uφ s' hs').mul_right_eq_zero.1 h0
    have hc1 := inv_spec π hl hnil hc
    have hc2 := inv_spec π hl hnil (hcf r)
    show Ring.inverse (algebraMap (OE E) C (cf r)) * φ (tf r) = _
    linear_combination (-(Ring.inverse (algebraMap (OE E) C (cf r)) *
      Ring.inverse (algebraMap (OE E) C c))) * hb +
      (Ring.inverse (algebraMap (OE E) C c) * φ t) * hc2 -
      (Ring.inverse (algebraMap (OE E) C (cf r)) * φ (tf r)) * hc1
  have z0 : ∀ x : R.R, x = 0 → x ∈ 𝔞 ⊔ RingHom.ker ξ ^ m := fun x hx => hx ▸ Submodule.zero_mem _
  have one_ne : (1 : OE E) ≠ 0 := one_ne_zero
  have sp1 : ∀ r t, r = g t → ψf r = φ t := fun r t h => by
    rw [spec r 1 1 t one_nP one_ne (z0 _ (by simp [h]))]; simp
  let ψ : R.R →ₐ[OE E] C :=
    { toFun := ψf
      map_one' := by rw [sp1 1 1 (by simp)]; simp
      map_zero' := by rw [sp1 0 0 (by simp)]; simp
      map_mul' := fun r r' => by
        have hm' : (sf r * sf r') * (algebraMap _ R.R (cf r * cf r') * (r * r') - g (tf r * tf r')) =
            (algebraMap _ R.R (cf r) * r * sf r) * (sf r' * (algebraMap _ R.R (cf r') * r' - g (tf r'))) +
            (g (tf r') * sf r') * (sf r * (algebraMap _ R.R (cf r) * r - g (tf r))) := by
          simp only [map_mul]; ring
        rw [spec (r * r') _ _ _ (nP _ _ (hsf r) (hsf r')) (mul_ne_zero (hcf r) (hcf r'))
          (by rw [hm']; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (htf r')) (Ideal.mul_mem_left _ _ (htf r)))]
        have hicc := inv_spec π hl hnil (mul_ne_zero (hcf r) (hcf r'))
        have hic := inv_spec π hl hnil (hcf r)
        have hic' := inv_spec π hl hnil (hcf r')
        show _ = Ring.inverse (algebraMap (OE E) C (cf r)) * φ (tf r) *
          (Ring.inverse (algebraMap (OE E) C (cf r')) * φ (tf r'))
        rw [map_mul] at hicc ⊢
        rw [map_mul]
        linear_combination (φ (tf r) * φ (tf r')) * (Ring.inverse (algebraMap (OE E) C (cf r)) *
          Ring.inverse (algebraMap (OE E) C (cf r')) * hicc -
          Ring.inverse (algebraMap (OE E) C (cf r) * algebraMap (OE E) C (cf r')) *
          Ring.inverse (algebraMap (OE E) C (cf r')) * algebraMap (OE E) C (cf r') * hic -
          Ring.inverse (algebraMap (OE E) C (cf r) * algebraMap (OE E) C (cf r')) * hic')
      map_add' := fun r r' => by
        have hm' : (sf r * sf r') * (algebraMap _ R.R (cf r * cf r') * (r + r') -
            g (algebraMap _ T.R (cf r') * tf r + algebraMap _ T.R (cf r) * tf r')) =
            (algebraMap _ R.R (cf r') * sf r') * (sf r * (algebraMap _ R.R (cf r) * r - g (tf r))) +
            (algebraMap _ R.R (cf r) * sf r) * (sf r' * (algebraMap _ R.R (cf r') * r' - g (tf r'))) := by
          simp only [map_mul, map_add, AlgHom.commutes]; ring
        rw [spec (r + r') _ _ _ (nP _ _ (hsf r) (hsf r')) (mul_ne_zero (hcf r) (hcf r'))
          (by rw [hm']; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (htf r)) (Ideal.mul_mem_left _ _ (htf r')))]
        have hicc := inv_spec π hl hnil (mul_ne_zero (hcf r) (hcf r'))
        have hic := inv_spec π hl hnil (hcf r)
        have hic' := inv_spec π hl hnil (hcf r')
        show _ = Ring.inverse (algebraMap (OE E) C (cf r)) * φ (tf r) +
          Ring.inverse (algebraMap (OE E) C (cf r')) * φ (tf r')
        rw [map_mul] at hicc ⊢
        simp only [map_add, map_mul, AlgHom.commutes]
        linear_combination (φ (tf r) * Ring.inverse (algebraMap (OE E) C (cf r)) +
          φ (tf r') * Ring.inverse (algebraMap (OE E) C (cf r'))) * hicc -
          φ (tf r) * Ring.inverse (algebraMap (OE E) C (cf r) * algebraMap (OE E) C (cf r')) *
            algebraMap (OE E) C (cf r') * hic -
          φ (tf r') * Ring.inverse (algebraMap (OE E) C (cf r) * algebraMap (OE E) C (cf r')) *
            algebraMap (OE E) C (cf r) * hic'
      commutes' := fun o => by
        show ψf _ = _
        rw [sp1 _ (algebraMap _ T.R o) (by simp)]; simp }
  refine ⟨ψ, ?_, ?_, ?_⟩
  · ext r
    show π (ψf r) = _
    have hN : 𝔞 ⊔ RingHom.ker ξ ^ m ≤ RingHom.ker ξ := sup_le h𝔞ξ (Ideal.pow_le_self hm)
    have h1 := hN (htf r)
    rw [RingHom.mem_ker] at h1
    simp only [map_mul, map_sub, AlgHom.commutes] at h1
    have hs : ξ (sf r) ≠ 0 := fun h => hsf r (by simpa [RingHom.mem_ker] using h)
    have h2' := (mul_eq_zero.1 h1).resolve_left hs
    have h3' : algebraMap (OE E) (Ql l) (cf r) * algebraMap (OE E) (Ql l) (ξ r) =
        algebraMap (OE E) (Ql l) (ξ (g (tf r))) := by
      rw [← map_mul]; congr 1; simpa using (sub_eq_zero.1 h2')
    have hi := congrArg π (inv_spec π hl hnil (hcf r))
    simp only [map_mul, map_one, AlgHom.commutes] at hi
    simp only [ψf, map_mul, hπφ, pt_apply]
    linear_combination (algebraMap (OE E) (Ql l) (ξ r)) * hi - π (Ring.inverse (algebraMap (OE E) C (cf r))) * h3'
  · ext t
    exact sp1 _ t rfl
  · intro a ha
    rw [RingHom.mem_ker]
    show ψf a = 0
    rw [spec a 1 1 0 one_nP one_ne (by simpa using (Ideal.mem_sup_left ha : a ∈ 𝔞 ⊔ RingHom.ker ξ ^ m))]
    simp

theorem lift_of (h : FramedDeformation.T.HtPt) (hA : FramedDeformation.SmoothPointStatements.Alg) : FramedDeformation.T.SmoothPointLift := by
  intro l _ E T R I g ξ 𝔮 𝔞 D hE hq h𝔞q hI hqξ hkd hTan hrel C _ _ π hl hnil
  obtain ⟨n, hn⟩ := hnil
  have hK : RingHom.ker π ^ (n + 1) = ⊥ :=
    le_bot_iff.1 ((Ideal.pow_le_pow_right (Nat.le_succ n)).trans (le_of_eq hn))
  have hqpt : 𝔮 ≤ RingHom.ker (OPt.pt ξ) := by rw [ker_pt]; exact hqξ
  have hht := (h l E R 𝔮 (OPt.pt ξ) D hE hq hqpt).1 hkd
  rw [ker_pt] at hht
  obtain ⟨h1, h2, h3⟩ := hA l E T R I g ξ 𝔮 𝔞 D (n + 1) hE hq h𝔞q hI hqξ hht hTan hrel
  refine ⟨fun ψ hψ h𝔞ψ => ?_, fun φ hφ hIφ => ?_⟩
  · intro r hr
    obtain ⟨s, hs, hsr⟩ := h1 r hr
    have hπψ : ∀ x, π (ψ x) = algebraMap (OE E) (Ql l) (ξ x) := fun x => by
      have := AlgHom.congr_fun hψ x; simpa [pt_apply] using this
    have hk := kill ψ (RingHom.ker π) (RingHom.ker ξ) 𝔞 (n + 1) hK
      (fun p hp => by rw [RingHom.mem_ker] at hp ⊢; rw [hπψ, hp, map_zero]) (fun a ha => h𝔞ψ ha) _ hsr
    rw [map_mul] at hk
    have hu : IsUnit (ψ s) :=
      unit_C π hl ⟨n, hn⟩ (o := ξ s) (fun h0 => hs (RingHom.mem_ker.2 h0)) (hπψ s)
    rw [RingHom.mem_ker]; exact hu.mul_right_eq_zero.1 hk
  · exact lift_exists g ξ I 𝔞 (n + 1) (Nat.succ_ne_zero n) (h𝔞q.trans hqξ) h2 h3 π hl ⟨n, hn⟩ hK φ hφ hIφ

end FramedDeformation.PointKernel
end
end
section

open MvPolynomial

namespace FramedDeformation.SmKeyMain

theorem eq_C_of_isHomogeneous_zero {K : Type} [CommRing K] {D : ℕ} {G : MvPolynomial (Fin D) K}
    (hG : G.IsHomogeneous 0) : G = C (coeff 0 G) := by
  ext β
  rw [CompatibilityTheory.MvPolynomial.coeff_C]
  split_ifs with h
  · rw [h]
  · by_contra hc
    have h1 := hG hc
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
    refine h ?_
    ext i
    have h2 : β i = 0 := by
      have h3 : ∑ j, β j = 0 := by simpa using h1
      exact (Finset.sum_eq_zero_iff.mp h3) i (Finset.mem_univ i)
    simpa using h2.symm

end FramedDeformation.SmKeyMain

namespace FramedDeformation.SmoothPointStatements

theorem key_holds : FramedDeformation.SmoothPointStatements.Key := by
  intro K A _ _ _ _ _ _ P D n x hP hK hD hx hgen F s hs hsF d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd
  by_contra hne
  have hlow : ∀ e < d, homogeneousComponent e F = 0 := fun e he => ih e he (he.trans hd)
  set I : Ideal A := Ideal.span (Set.range x) with hIdef
  have hIP : I ≤ P := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  set G := homogeneousComponent d F with hGdef
  have hG : G.IsHomogeneous d := homogeneousComponent_isHomogeneous d F
  have hF' : aeval x (F - G) ∈ I ^ (d + 1) := by
    refine FramedDeformation.KeyAevalLemmas.aeval_mem_pow I x _ (fun i => Ideal.subset_span ⟨i, rfl⟩) fun e he => ?_
    rw [map_sub]
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with h1 | rfl
    · rw [hlow e h1, homogeneousComponent_of_mem hG, if_neg h1.ne, sub_zero]
    · rw [homogeneousComponent_of_mem hG, if_pos rfl, sub_self]
  have hSG0 : s * aeval x G ∈ P ^ (d + 1) := by
    have h1 : s * aeval x G = s * aeval x F - s * aeval x (F - G) := by
      rw [map_sub]; ring
    rw [h1]
    exact Ideal.sub_mem _ (Ideal.pow_le_pow_right hd hsF)
      (Ideal.mul_mem_left _ _ (Ideal.pow_right_mono hIP _ hF'))
  have hgen' : ∀ p ∈ P, ∃ u, u ∉ P ∧ u * p ∈ I ⊔ P ^ 2 := fun p hp => by
    obtain ⟨u, hu, h⟩ := hgen p hp
    exact ⟨u, hu, h⟩
  obtain ⟨u, hu, huG⟩ := FramedDeformation.KeyAevalLemmas.loc_pow P I hIP hgen' _ _ hSG0
  have hS : u * s ∉ P := fun h => (hP.mem_or_mem h).elim hu hs
  have hSG : (u * s) * aeval x G ∈ I ^ (d + 1) := by rwa [mul_assoc]
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have h0 := FramedDeformation.SmKeyMain.eq_C_of_isHomogeneous_zero hG
    have hc : coeff 0 G ≠ 0 := fun hc => hne (by rw [h0, hc, map_zero])
    have h1 : (u * s) * algebraMap K A (coeff 0 G) ∈ P := by
      have h2 := hIP (by simpa using hSG : (u * s) * aeval x G ∈ I)
      rwa [h0, aeval_C] at h2
    exact (hP.mem_or_mem h1).elim hS (hK _ hc)
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin D → K, eval lam G ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (MvPolynomial.funext fun l => by rw [hall l, map_zero])
  have hk : ∃ k, lam k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := FramedDeformation.KeyAevalLemmas.aeval_scale (C := K) hG 0 lam
    have h2 : (fun i => (0 : K) * lam i) = lam := by
      funext i; rw [zero_mul, hall i]
    rw [h2, zero_pow hdpos.ne', zero_mul, aeval_eq_eval] at h1
    exact hlam h1
  obtain ⟨k, hk⟩ := hk
  have hloc : ∀ p ∈ P, ∃ v, v ∉ P ∧ v * p ∈ I := fun p hp => by
    have hp1 : p ∈ P ^ 1 := by simpa using hp
    obtain ⟨v, hv, h⟩ := FramedDeformation.KeyAevalLemmas.loc_pow P I hIP hgen' 1 p hp1
    exact ⟨v, hv, by simpa using h⟩
  exact FramedDeformation.KeyAevalLemmas.core P x hK hD hx hloc hG lam hlam k hk _ hS hSG

end FramedDeformation.SmoothPointStatements

end
section

open MvPolynomial

noncomputable section
namespace FramedDeformation.GeneratorRepresentationDescent

variable {K B : Type} [CommRing K] [CommRing B] [Algebra K B] {D : ℕ}

def Rep (K : Type) [CommRing K] [Algebra K B] (y : Fin D → B) (I : Ideal B) (b : B) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∃ F : MvPolynomial (Fin D) K, algebraMap K B c * b - aeval y F ∈ I

theorem const_mul_ne {P : Ideal B} (hP : P.IsPrime) (hK : ∀ c : K, c ≠ 0 → algebraMap K B c ∉ P)
    {c d : K} (hc : c ≠ 0) (hd : d ≠ 0) : c * d ≠ 0 := by
  intro h
  have h0 : algebraMap K B c * algebraMap K B d ∈ P := by
    rw [← map_mul, h, map_zero]; exact P.zero_mem
  rcases hP.mem_or_mem h0 with h1 | h1
  · exact hK c hc h1
  · exact hK d hd h1

theorem const_one_ne {P : Ideal B} (hP : P.IsPrime) : (1 : K) ≠ 0 := by
  intro h
  have h1 : (1 : B) = 0 := by
    rw [← map_one (algebraMap K B), h, map_zero]
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ P.zero_mem))

theorem rep_add {P : Ideal B} (hP : P.IsPrime) (hK : ∀ c : K, c ≠ 0 → algebraMap K B c ∉ P)
    {y : Fin D → B} {I : Ideal B} {a b : B} (ha : Rep K y I a) (hb : Rep K y I b) :
    Rep K y I (a + b) := by
  obtain ⟨c, hc, F, hF⟩ := ha
  obtain ⟨d, hd, G, hG⟩ := hb
  refine ⟨c * d, const_mul_ne hP hK hc hd, C d * F + C c * G, ?_⟩
  have e : algebraMap K B (c * d) * (a + b) - aeval y (C d * F + C c * G) =
      algebraMap K B d * (algebraMap K B c * a - aeval y F) +
        algebraMap K B c * (algebraMap K B d * b - aeval y G) := by
    simp only [map_mul, map_add, aeval_C]; ring
  rw [e]
  exact I.add_mem (I.mul_mem_left _ hF) (I.mul_mem_left _ hG)

theorem mul_mem_sup {P N : Ideal B} {i j : ℕ} {a b : B} (ha : a ∈ P ^ i ⊔ N) (hb : b ∈ P ^ j ⊔ N) :
    a * b ∈ P ^ (i + j) ⊔ N := by
  obtain ⟨a1, h1, a2, h2, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨b1, h3, b2, h4, rfl⟩ := Submodule.mem_sup.1 hb
  have e : (a1 + a2) * (b1 + b2) = a1 * b1 + (a1 * b2 + a2 * (b1 + b2)) := by ring
  rw [e, pow_add]
  exact Submodule.add_mem_sup (Ideal.mul_mem_mul h1 h3)
    (N.add_mem (N.mul_mem_left _ h4) (N.mul_mem_right _ h2))

theorem span_rep {P : Ideal B} {y : Fin D → B} (hy : ∀ i, y i ∈ P)
    (hs : ∀ b, ∃ c : K, b - algebraMap K B c ∈ P) {w : B} (hw : w ∈ Ideal.span (Set.range y)) :
    ∃ F : MvPolynomial (Fin D) K, w - aeval y F ∈ P ^ 2 := by
  have hle : Ideal.span (Set.range y) ≤ P :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hy i)
  induction hw using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨X i, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨F, hF⟩ := iha
    obtain ⟨G, hG⟩ := ihb
    refine ⟨F + G, ?_⟩
    have e : a + b - aeval y (F + G) = (a - aeval y F) + (b - aeval y G) := by
      simp only [map_add]; ring
    rw [e]
    exact Ideal.add_mem _ hF hG
  | smul r a ha iha =>
    obtain ⟨F, hF⟩ := iha
    obtain ⟨c, hc⟩ := hs r
    refine ⟨C c * F, ?_⟩
    have e : r • a - aeval y (C c * F) =
        (r - algebraMap K B c) * a + algebraMap K B c * (a - aeval y F) := by
      simp only [map_mul, aeval_C, smul_eq_mul]; ring
    rw [e]
    refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hF)
    rw [pow_two]
    exact Ideal.mul_mem_mul hc (hle ha)

theorem rep_prime {P N : Ideal B} {y : Fin D → B}
    (hy : ∀ i, y i ∈ P) (hs : ∀ b, ∃ c : K, b - algebraMap K B c ∈ P)
    (hl : ∀ p ∈ P, ∃ s ∉ P, s * p ∈ Ideal.span (Set.range y) ⊔ P ^ 2 ⊔ N) {p : B} (hp : p ∈ P) :
    Rep K y (P ^ 2 ⊔ N) p := by
  obtain ⟨s, hsP, h⟩ := hl p hp
  obtain ⟨c, hc⟩ := hs s
  have c0 : c ≠ 0 := by
    rintro rfl
    apply hsP
    simpa using hc
  obtain ⟨u, hu, n, hn, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨v, hv, q, hq, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨F, hF⟩ := span_rep (K := K) hy hs hv
  refine ⟨c, c0, F, ?_⟩
  have e2 : algebraMap K B c * p - aeval y F =
      ((v - aeval y F) + q - (s - algebraMap K B c) * p) + n := by
    linear_combination (-1 : B) * e
  rw [e2]
  refine Submodule.add_mem_sup (sub_mem (add_mem hF hq) ?_) hn
  rw [pow_two]
  exact Ideal.mul_mem_mul hc hp

theorem rep_level {P N : Ideal B} {y : Fin D → B} (hP : P.IsPrime)
    (hK : ∀ c : K, c ≠ 0 → algebraMap K B c ∉ P)
    (hy : ∀ i, y i ∈ P) (hs : ∀ b, ∃ c : K, b - algebraMap K B c ∈ P)
    (hl : ∀ p ∈ P, ∃ s ∉ P, s * p ∈ Ideal.span (Set.range y) ⊔ P ^ 2 ⊔ N) (k : ℕ) :
    ∀ b ∈ P ^ k, Rep K y (P ^ (k + 1) ⊔ N) b := by
  induction k with
  | zero =>
    intro b _
    obtain ⟨c, hc⟩ := hs b
    refine ⟨1, const_one_ne hP, C c, Ideal.mem_sup_left ?_⟩
    simpa [aeval_C] using hc
  | succ k ih =>
    intro b hb
    rw [pow_succ] at hb
    refine Submodule.mul_induction_on (C := fun b => Rep K y (P ^ (k + 1 + 1) ⊔ N) b) hb ?_ ?_
    · intro u hu p hp
      obtain ⟨c, hc, F, hF⟩ := ih u hu
      obtain ⟨d, hd, G, hG⟩ := rep_prime (K := K) (N := N) hy hs hl hp
      refine ⟨c * d, const_mul_ne hP hK hc hd, F * G, ?_⟩
      have hle : P ^ (k + 1) ⊔ N ≤ P ^ k ⊔ N := sup_le_sup_right (Ideal.pow_le_pow_right (by omega)) N
      have hFm : aeval y F ∈ P ^ k ⊔ N := by
        have e : aeval y F = algebraMap K B c * u - (algebraMap K B c * u - aeval y F) := by ring
        rw [e]
        exact sub_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hu)) (hle hF)
      have e : algebraMap K B (c * d) * (u * p) - aeval y (F * G) =
          (algebraMap K B c * u - aeval y F) * (algebraMap K B d * p) +
            aeval y F * (algebraMap K B d * p - aeval y G) := by
        simp only [map_mul]; ring
      rw [e]
      have h1 : algebraMap K B d * p ∈ P ^ 1 ⊔ N :=
        Ideal.mem_sup_left (by rw [pow_one]; exact P.mul_mem_left _ hp)
      exact Ideal.add_mem _ (mul_mem_sup hF h1) (mul_mem_sup (i := k) (j := 2) hFm hG)
    · intro a b ha hb
      exact rep_add hP hK ha hb

theorem rep_descend {P N : Ideal B} {y : Fin D → B} {n : ℕ} (hP : P.IsPrime)
    (hK : ∀ c : K, c ≠ 0 → algebraMap K B c ∉ P)
    (hy : ∀ i, y i ∈ P) (hn : P ^ n ≤ N) (hs : ∀ b, ∃ c : K, b - algebraMap K B c ∈ P)
    (hl : ∀ p ∈ P, ∃ s ∉ P, s * p ∈ Ideal.span (Set.range y) ⊔ P ^ 2 ⊔ N) (j : ℕ) :
    ∀ (k : ℕ) (b : B), n ≤ k + j → b ∈ P ^ k → Rep K y N b := by
  induction j with
  | zero =>
    intro k b h hb
    refine ⟨1, const_one_ne hP, 0, ?_⟩
    have hbN : b ∈ N := hn (Ideal.pow_le_pow_right (by omega) hb)
    simpa using hbN
  | succ j ih =>
    intro k b h hb
    obtain ⟨c, hc, F, hF⟩ := rep_level (K := K) (N := N) hP hK hy hs hl k b hb
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 hF
    obtain ⟨d, hd, G, hG⟩ := ih (k + 1) u (by omega) hu
    refine ⟨d * c, const_mul_ne hP hK hd hc, C d * F + G, ?_⟩
    have e2 : algebraMap K B (d * c) * b - aeval y (C d * F + G) =
        (algebraMap K B d * u - aeval y G) + algebraMap K B d * v := by
      simp only [map_mul, map_add, aeval_C]
      linear_combination (-algebraMap K B d) * e
    rw [e2]
    exact N.add_mem hG (N.mul_mem_left _ hv)

end FramedDeformation.GeneratorRepresentationDescent

theorem FramedDeformation.SmoothPointStatements.gen_holds : FramedDeformation.SmoothPointStatements.Gen := by
  intro K B _ _ _ _ P N D n y hP hK hy hn hs hl b
  obtain ⟨c, hc, F, hF⟩ := FramedDeformation.GeneratorRepresentationDescent.rep_descend hP hK hy hn hs hl n 0 b (by omega) (by simp)
  exact ⟨1, (Ideal.ne_top_iff_one P).1 hP.ne_top, c, hc, F, by simpa using hF⟩

end
end
section

noncomputable section
namespace FramedDeformation.CotangentDerivationCount

variable {O Ω : Type} [CommRing O] [IsDomain O] [Field Ω] [Algebra O Ω]

theorem exists_functional (hinj : Function.Injective (algebraMap O Ω)) {M : Type} [AddCommGroup M]
    [Module O M] (m : M) (hm : ∀ o : O, o ≠ 0 → o • m ≠ 0) : ∃ f : M →ₗ[O] Ω, f m ≠ 0 := by
  classical
  let K := FractionRing O
  let S := nonZeroDivisors O
  let v : M →ₗ[O] LocalizedModule S M := LocalizedModule.mkLinearMap S M
  have hv : v m ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff S v).1 h
    exact hm c (nonZeroDivisors.ne_zero c.2) hc
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K (LocalizedModule S M), φ (v m) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv ((Module.forall_dual_apply_eq_zero_iff K (v m)).1 hcon)
  let L : K →+* Ω := IsFractionRing.lift hinj
  refine ⟨{ toFun := fun x => L (φ (v x))
            map_add' := fun x y => by simp
            map_smul' := fun o x => ?_ }, ?_⟩
  · have h1 : v (o • x) = algebraMap O K o • v x := by
      rw [map_smul, algebraMap_smul]
    simp only [RingHom.id_apply]
    rw [h1, map_smul, smul_eq_mul, map_mul, IsFractionRing.lift_algebraMap, Algebra.smul_def]
  · intro h
    exact hφ ((map_eq_zero L).1 h)

variable {R : Type} [CommRing R] [Algebra O R]

def IsDer (Ω : Type) [Field Ω] [Algebra O Ω] (ξ : R →ₐ[O] O) (I : Ideal R) (D : R →ₗ[O] Ω) : Prop :=
  (∀ a b, D (a * b) = algebraMap O Ω (ξ a) * D b + algebraMap O Ω (ξ b) * D a) ∧ ∀ a ∈ I, D a = 0

theorem sub_mem_ker (ξ : R →ₐ[O] O) (r : R) : r - algebraMap O R (ξ r) ∈ RingHom.ker ξ := by
  simp [RingHom.mem_ker]

theorem exists_der (hinj : Function.Injective (algebraMap O Ω)) (ξ : R →ₐ[O] O) (N : Ideal R)
    (hP2 : RingHom.ker ξ ^ 2 ≤ N) (p : R) (hp : p ∈ RingHom.ker ξ)
    (hnt : ∀ o : O, o ≠ 0 → algebraMap O R o * p ∉ N) :
    ∃ D : R →ₗ[O] Ω, (∀ a b, D (a * b) = algebraMap O Ω (ξ a) * D b + algebraMap O Ω (ξ b) * D a) ∧
      (∀ r, r - algebraMap O R (ξ r) ∈ N → D r = 0) ∧ D p ≠ 0 := by
  let q : R →ₗ[O] R ⧸ N := (Ideal.Quotient.mkₐ O N).toLinearMap
  have hq : ∀ r, q r = Ideal.Quotient.mk N r := fun _ => rfl
  obtain ⟨f, hf⟩ := exists_functional (Ω := Ω) hinj (q p) (fun o ho h => hnt o ho (by
    rw [← map_smul, hq, Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def] at h
    exact h))
  let π : R →ₗ[O] R := LinearMap.id - (Algebra.linearMap O R).comp ξ.toLinearMap
  have hπ : ∀ r, π r = r - algebraMap O R (ξ r) := fun _ => rfl
  refine ⟨f.comp (q.comp π), fun a b => ?_, fun r hr => ?_, ?_⟩
  · have hk : (a - algebraMap O R (ξ a)) * (b - algebraMap O R (ξ b)) ∈ N :=
      hP2 (by rw [pow_two]; exact Ideal.mul_mem_mul (sub_mem_ker ξ a) (sub_mem_ker ξ b))
    have e : π (a * b) = (a - algebraMap O R (ξ a)) * (b - algebraMap O R (ξ b)) +
        (ξ a • π b + ξ b • π a) := by
      simp only [hπ, map_mul, Algebra.smul_def]
      ring
    simp only [LinearMap.comp_apply]
    rw [e, map_add, hq _, Ideal.Quotient.eq_zero_iff_mem.2 hk, zero_add, map_add, map_smul,
      map_smul, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
  · simp only [LinearMap.comp_apply]
    rw [hπ, hq, Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero]
  · simp only [LinearMap.comp_apply]
    have : π p = p := by
      rw [hπ, RingHom.mem_ker.1 hp, map_zero, sub_zero]
    rwa [this]

def Good (Ω : Type) [Field Ω] [Algebra O Ω] (ξ : R →ₐ[O] O) (I : Ideal R) (m : ℕ) : Prop :=
  ∃ (D : Fin m → R →ₗ[O] Ω) (b : Fin m → R), (∀ i, IsDer Ω ξ I (D i)) ∧
    (∀ i, b i ∈ RingHom.ker ξ) ∧ ∀ i j, D i (b j) = if i = j then 1 else 0

def Gens (ξ : R →ₐ[O] O) (I : Ideal R) {ι : Type} (y : ι → R) : Prop :=
  ∀ p ∈ RingHom.ker ξ, ∃ s ∉ RingHom.ker ξ,
    s * p ∈ Ideal.span (Set.range y) ⊔ RingHom.ker ξ ^ 2 ⊔ I

theorem IsDer.smul {ξ : R →ₐ[O] O} {I : Ideal R} {D : R →ₗ[O] Ω} (h : IsDer Ω ξ I D) (c : Ω) :
    IsDer Ω ξ I (c • D) :=
  ⟨fun a b => by simp only [LinearMap.smul_apply, h.1, smul_eq_mul]; ring,
    fun a ha => by simp [h.2 a ha]⟩

theorem IsDer.sub {ξ : R →ₐ[O] O} {I : Ideal R} {D D' : R →ₗ[O] Ω} (h : IsDer Ω ξ I D)
    (h' : IsDer Ω ξ I D') : IsDer Ω ξ I (D - D') :=
  ⟨fun a b => by simp only [LinearMap.sub_apply, h.1, h'.1]; ring,
    fun a ha => by simp [h.2 a ha, h'.2 a ha]⟩

theorem good_succ (hinj : Function.Injective (algebraMap O Ω)) (ξ : R →ₐ[O] O) (I : Ideal R)
    (hI : I ≤ RingHom.ker ξ) {m : ℕ} (D : Fin m → R →ₗ[O] Ω) (b : Fin m → R)
    (hD : ∀ i, IsDer Ω ξ I (D i)) (hb : ∀ i, b i ∈ RingHom.ker ξ)
    (hdual : ∀ i j, D i (b j) = if i = j then 1 else 0) (hng : ¬ Gens ξ I b) : Good Ω ξ I (m + 1) := by
  classical
  unfold Gens at hng
  push Not at hng
  obtain ⟨p, hp, hs⟩ := hng
  set N : Ideal R := Ideal.span (Set.range b) ⊔ RingHom.ker ξ ^ 2 ⊔ I with hN
  have hP2 : RingHom.ker ξ ^ 2 ≤ N := le_sup_of_le_left le_sup_right
  have hIN : I ≤ N := le_sup_right
  have hbN : ∀ j, b j ∈ N := fun j =>
    (le_sup_of_le_left le_sup_left : Ideal.span (Set.range b) ≤ N) (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨D0, hder, hvan, hne⟩ := exists_der (Ω := Ω) hinj ξ N hP2 p hp (fun o ho hmem =>
    hs (algebraMap O R o) (by simpa [RingHom.mem_ker] using ho) hmem)
  have hker : ∀ r ∈ RingHom.ker ξ, r ∈ N → D0 r = 0 := fun r hr hrN =>
    hvan r (by rw [RingHom.mem_ker.1 hr, map_zero, sub_zero]; exact hrN)
  let D1 : R →ₗ[O] Ω := (D0 p)⁻¹ • D0
  have h1 : IsDer Ω ξ I D1 := IsDer.smul
    ⟨hder, fun a ha => hker a (hI ha) (hIN ha)⟩ _
  have h1p : D1 p = 1 := by simp [D1, hne]
  have h1b : ∀ j, D1 (b j) = 0 := fun j => by simp [D1, hker _ (hb j) (hbN j)]
  refine ⟨Fin.cons D1 fun i => D i - D i p • D1, Fin.cons p b, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using h1
    · simpa using (hD i).sub (h1.smul _)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hp
    · simpa using hb i
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [h1p]
    · simp [h1b, (Fin.succ_ne_zero j).symm]
    · simp [h1p, Fin.succ_ne_zero]
    · simp [h1b, hdual, Fin.succ_inj]

theorem exists_gens (hinj : Function.Injective (algebraMap O Ω)) (ξ : R →ₐ[O] O) (I : Ideal R)
    (hI : I ≤ RingHom.ker ξ) (d : ℕ) (hbd : ¬ Good Ω ξ I (d + 1)) :
    ∃ y : Fin d → R, (∀ i, y i ∈ RingHom.ker ξ) ∧ Gens ξ I y := by
  classical
  have key : ∀ m, m ≤ d + 1 → (∃ y : Fin d → R, (∀ i, y i ∈ RingHom.ker ξ) ∧ Gens ξ I y) ∨
      Good Ω ξ I m := by
    intro m
    induction m with
    | zero => exact fun _ => Or.inr ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with h | ⟨D, b, hD, hb, hdual⟩
      · exact Or.inl h
      · by_cases hg : Gens ξ I b
        · left
          refine ⟨fun i => if h : i.val < m then b ⟨i.val, h⟩ else 0, fun i => ?_, fun p hp => ?_⟩
          · dsimp only
            split_ifs with h
            · exact hb _
            · exact zero_mem _
          · obtain ⟨s, hs, hmem⟩ := hg p hp
            refine ⟨s, hs, ?_⟩
            have hle : Ideal.span (Set.range b) ≤ Ideal.span (Set.range
                fun i : Fin d => if h : i.val < m then b ⟨i.val, h⟩ else 0) := by
              refine Ideal.span_le.2 ?_
              rintro _ ⟨j, rfl⟩
              refine Ideal.subset_span ⟨⟨j.val, by omega⟩, ?_⟩
              simp
            have h2 := sup_le_sup_right (sup_le_sup_right hle (RingHom.ker ξ ^ 2)) I
            exact h2 hmem
        · exact Or.inr (good_succ hinj ξ I hI D b hD hb hdual hg)
  rcases key (d + 1) le_rfl with h | h
  · exact h
  · exact absurd h hbd

theorem finite_of_eval {F W S : Type} [Field F] [AddCommGroup W] [Module F W] [Finite S]
    (e : W → S → F) (hadd : ∀ w w', e (w + w') = e w + e w') (hsm : ∀ (c : F) w, e (c • w) = c • e w)
    (hinj : ∀ w, e w = 0 → w = 0) : Module.Finite F W := by
  let e' : W →ₗ[F] (S → F) := { toFun := e, map_add' := hadd, map_smul' := hsm }
  exact Module.Finite.of_injective e' (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 hinj))

theorem card_le_finrank {F W : Type} [Field F] [AddCommGroup W] [Module F W] [Module.Finite F W]
    {m : ℕ} (v : Fin m → W) (ev : Fin m → W → F) (hadd : ∀ j w w', ev j (w + w') = ev j w + ev j w')
    (hsm : ∀ j (c : F) w, ev j (c • w) = c * ev j w)
    (hdual : ∀ i j, ev j (v i) = if i = j then 1 else 0) : m ≤ Module.finrank F W := by
  classical
  let e : Fin m → W →ₗ[F] F := fun j =>
    { toFun := ev j, map_add' := hadd j, map_smul' := hsm j }
  have hli : LinearIndependent F v := by
    refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
    have h0 := congrArg (e j) hc
    rw [map_zero] at h0
    simpa [map_sum, e, hdual] using h0
  simpa using hli.fintype_card_le_finrank

end FramedDeformation.CotangentDerivationCount
end
end
