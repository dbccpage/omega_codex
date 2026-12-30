import Gln.PadicHodgeTheory.PeriodRings.GaussNormCompletion

open WittVector NNReal Filter Topology
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {F S : Type} [Field F] [CommRing S] [Algebra S F] [CharP S p]
  [PerfectRing S p] {v : Valuation F ℝ≥0} {hv : v.Integers S} {ρ : Set.Ioo (0 : ℝ≥0) 1}

local notation "B" => GaussNormCompletionRing p hv ρ

theorem iterate_fr_ιB (n : ℕ) (a : WittVector p S) :
    fr^[n] (ιB p hv ρ a) = ιB p hv ρ (frobenius^[n] a) :=
  (Function.Semiconj.iterate_right (fun a => (fr_ιB a).symm) n a).symm

theorem iterate_fr_p (n : ℕ) : fr^[n] (p : B) = p := by
  rw [← RingHom.coe_pow, map_natCast]

theorem mul_mem_Bpp (y : B) {x : B} (h : x ∈ Bpp p hv ρ ⊤) : y * x ∈ Bpp p hv ρ ⊤ := by
  rw [mem_Bpp_top, tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using h.const_mul ‖y‖)
  rw [iterate_map_mul, norm_mul]
  gcongr
  exact norm_fr_iterate_le n y

theorem add_mem_Bpp {x y : B} (h : x ∈ Bpp p hv ρ ⊤) (h' : y ∈ Bpp p hv ρ ⊤) :
    x + y ∈ Bpp p hv ρ ⊤ := by
  rw [mem_Bpp_top] at h h' ⊢
  simpa using h.add h'

theorem iterate_fr_mem_Bpp (m : ℕ) {x : B} (h : x ∈ Bpp p hv ρ ⊤) : fr^[m] x ∈ Bpp p hv ρ ⊤ := by
  rw [mem_Bpp_top] at h ⊢
  simpa only [Function.iterate_add_apply] using (tendsto_add_atTop_iff_nat m).2 h

theorem ιB_mem_Bpp {a : WittVector p S} (h : ∀ n, v (algebraMap _ _ (a.coeff n)) < 1) :
    ιB p hv ρ a ∈ Bpp p hv ρ ⊤ :=
  subset_closure ⟨0, a, fun n => ⟨trivial, h n⟩, by simp⟩

variable {F' S' : Type} [Field F'] [CommRing S'] [Algebra S' F'] [CharP S' p]
  [PerfectRing S' p] {v' : Valuation F' ℝ≥0} (hv' : v'.Integers S') (f : (ℕ → S) →+* S')

local notation "B'" => GaussNormCompletionRing p hv' ρ
local notation "𝒰" => hyperfilter ℕ

omit [CharP S p] [PerfectRing S p] [CharP S' p] [PerfectRing S' p] in
variable (p) in
theorem exists_wittUltralimitHom : ∃ g : (ℕ → WittVector p S) →+* WittVector p S',
    ∀ w i, (g w).coeff i = f fun n => (w n).coeff i := by
  let e := RingEquiv.ofBijective (RingHom.pi fun n => WittVector.map (p := p)
    (Pi.evalRingHom (fun _ : ℕ => S) n)) ⟨fun a b h => by
      ext i n
      exact congrArg (·.coeff i) (congrFun h n),
    fun w => ⟨mk p fun i n => (w n).coeff i, by ext; rfl⟩⟩
  refine ⟨(WittVector.map f).comp e.symm, fun w i => congrArg f (funext fun n => ?_)⟩
  exact congrArg (·.coeff i) (congrFun (e.apply_symm_apply w) n)

def gW : (ℕ → WittVector p S) →+* WittVector p S' := (exists_wittUltralimitHom p f).choose

omit [CharP S p] [PerfectRing S p] [CharP S' p] [PerfectRing S' p] in
theorem coeff_wittUltralimitHom (w : ℕ → WittVector p S) (i : ℕ) :
    (gW f w).coeff i = f fun n => (w n).coeff i := (exists_wittUltralimitHom p f).choose_spec w i

theorem gW_frobenius_iterate_comm (m : ℕ) (w : ℕ → WittVector p S) :
    gW f (fun n => frobenius^[m] (w n)) = frobenius^[m] (gW f w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext i
    simp only [Function.iterate_succ_apply', coeff_frobenius_charP, coeff_wittUltralimitHom, ← ih, ← map_pow]
    rfl

def gM {d : ℕ} : (ℕ → Matrix (Fin d) (Fin d) (WittVector p S)) →+*
    Matrix (Fin d) (Fin d) (WittVector p S') :=
  (gW f).mapMatrix.comp Matrix.piRingEquiv.symm.toRingHom

omit [CharP S p] [PerfectRing S p] [CharP S' p] [PerfectRing S' p] in
theorem gM_smul {d : ℕ} (s : ℕ → WittVector p S) (Y : ℕ → Matrix (Fin d) (Fin d) (WittVector p S)) :
    gM f (fun n => s n • Y n) = gW f s • gM f Y :=
  Matrix.ext fun i j => map_mul (gW f) s fun n => Y n i j

theorem gM_frobenius {d : ℕ} (m : ℕ) (Y : ℕ → Matrix (Fin d) (Fin d) (WittVector p S)) :
    gM f (fun n => (Y n).map frobenius^[m]) = (gM f Y).map frobenius^[m] :=
  Matrix.ext fun i j => gW_frobenius_iterate_comm f m fun n => Y n i j

variable (p hv ρ) in
def Pairs : Subring ((ℕ → B) × B') where
  carrier := {τ | ∃ (k : ℕ) (w : ℕ → WittVector p S),
    (p : (ℕ → B) × B') ^ k * τ = (fun n => ιB p hv ρ (w n), ιB p hv' ρ (gW f w))}
  zero_mem' := ⟨0, 0, by ext <;> simp⟩
  one_mem' := ⟨0, 1, by ext <;> simp⟩
  neg_mem' := fun ⟨k, w, h⟩ => ⟨k, -w, by rw [mul_neg, h]; ext <;> simp⟩
  mul_mem' := fun ⟨k, w, h⟩ ⟨k', w', h'⟩ => ⟨k + k', w * w', by
    rw [pow_add, mul_mul_mul_comm, h, h']; ext <;> simp⟩
  add_mem' := fun {a b} ⟨k, w, h⟩ ⟨k', w', h'⟩ => ⟨k + k', p ^ k' * w + p ^ k * w', by
    rw [show (p : (ℕ → B) × B') ^ (k + k') * (a + b) = p ^ k' * (p ^ k * a) + p ^ k * (p ^ k' * b) by
      ring, h, h']
    ext <;> simp⟩

theorem ιB_mem_pairs (w : ℕ → WittVector p S) :
    (fun n => ιB p hv ρ (w n), ιB p hv' ρ (gW f w)) ∈ Pairs p hv ρ hv' f := ⟨0, w, by simp⟩

variable {hv' f}

theorem fr_mem_pairs (m : ℕ) {τ} (h : τ ∈ Pairs p hv ρ hv' f) :
    (fun n => fr^[m] (τ.1 n), fr^[m] τ.2) ∈ Pairs p hv ρ hv' f := by
  obtain ⟨k, w, h⟩ := h
  refine ⟨k, fun n => frobenius^[m] (w n), Prod.ext (funext fun n => ?_) ?_⟩
  · simpa [iterate_fr_p, iterate_fr_ιB] using congrArg (fr^[m] <| ·.1 n) h
  · simpa [iterate_fr_p, iterate_fr_ιB, gW_frobenius_iterate_comm] using congrArg (fr^[m] ·.2) h

variable (hv hv' f) in
def Near (ε : ℝ) (x : ℕ → B) (x' : B') : Prop :=
  ∃ τ ∈ Pairs p hv ρ hv' f, ‖x' - τ.2‖ < ε ∧ ∀ᶠ n in 𝒰, ‖x n - τ.1 n‖ < ε

variable {ε : ℝ} {x y : ℕ → GaussNormCompletionRing p hv ρ} {x' y' : GaussNormCompletionRing p hv' ρ}

theorem norm_add_lt {G : Type*} [SeminormedAddGroup G] [IsUltrametricDist G] {a b : G}
    (h : ‖a‖ < ε) (h' : ‖b‖ < ε) : ‖a + b‖ < ε :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')

theorem Near.mono {δ : ℝ} (h : Near hv hv' f ε x x') (hε : ε ≤ δ) : Near hv hv' f δ x x' :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans_le hε, h.2.2.mono fun _ h => h.trans_le hε⟩

theorem Near.add (h : Near hv hv' f ε x x') (h' : Near hv hv' f ε y y') :
    Near hv hv' f ε (x + y) (x' + y') := by
  obtain ⟨τ, hτ, h1, h2⟩ := h
  obtain ⟨σ, hσ, h3, h4⟩ := h'
  refine ⟨τ + σ, add_mem hτ hσ, ?_, (h2.and h4).mono fun n h => ?_⟩
  · simpa only [Prod.snd_add, add_sub_add_comm] using norm_add_lt h1 h3
  · simpa only [Prod.fst_add, Pi.add_apply, add_sub_add_comm] using norm_add_lt h.1 h.2

theorem near_sum (hε : 0 < ε) {ι : Type} (s : Finset ι) {x : ι → ℕ → B} {x' : ι → B'}
    (h : ∀ i, Near hv hv' f ε (x i) (x' i)) :
    Near hv hv' f ε (∑ i ∈ s, x i) (∑ i ∈ s, x' i) :=
  Finset.sum_hom_rel (r := Near hv hv' f ε) ⟨0, zero_mem _, by simpa, by simp [hε]⟩
    fun i _ _ => (h i).add

theorem Near.ιB_mul (w : ℕ → WittVector p S) (h : Near hv hv' f ε x x') :
    Near hv hv' f ε (fun n => ιB p hv ρ (w n) * x n) (ιB p hv' ρ (gW f w) * x') := by
  obtain ⟨τ, hτ, h1, h2⟩ := h
  refine ⟨_, mul_mem (ιB_mem_pairs hv' f w) hτ, ?_, h2.mono fun n h => ?_⟩ <;>
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, ← mul_sub, norm_mul]
  · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ιB_le _)).trans_lt h1
  · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ιB_le _)).trans_lt h

theorem near_const {g : B →+* B'} (hg : ∀ a, g (ιB p hv ρ a) = ιB p hv' ρ (gW f fun _ => a))
    (hg' : ∀ x, ‖g x‖ ≤ ‖x‖) (hε : 0 < ε) (b : B) : Near hv hv' f ε (fun _ => b) (g b) := by
  obtain ⟨k, a, h⟩ := exists_ιB_near b hε
  have e : (p : B) ^ k * (((pB p hv ρ ^ k)⁻¹ : (B)ˣ) * ιB p hv ρ a) = ιB p hv ρ a :=
    Units.mul_inv_cancel_left (pB p hv ρ ^ k) _
  refine ⟨(fun _ => _, g _), ⟨k, fun _ => a, Prod.ext (funext fun _ => e) ?_⟩,
    map_sub g _ _ ▸ (hg' _).trans_lt h, .of_forall fun _ => h⟩
  simpa [hg] using congrArg g e

variable (hf : ∀ x : ℕ → S, Tendsto (fun n => v (algebraMap _ _ (x n))) (hyperfilter ℕ)
  (𝓝 (v' (algebraMap _ _ (f x)))))
include hf

theorem eventually_norm_lt {τ} (h : τ ∈ Pairs p hv ρ hv' f) (hε : ‖τ.2‖ < ε) :
    ∀ᶠ n in 𝒰, ‖τ.1 n‖ < ε := by
  obtain ⟨k, w, h⟩ := h
  have hρ : (0 : ℝ) < (ρ.1 : ℝ) ^ k := pow_pos ρ.2.1 k
  have h1 (n) : (ρ.1 : ℝ) ^ k * ‖τ.1 n‖ = WittGaussValuation.gaussValuation hv ρ (w n) := by
    simpa [norm_p_gaussCompletion, norm_ιB] using congrArg (‖·.1 n‖) h
  have h2 : (ρ.1 : ℝ) ^ k * ‖τ.2‖ = WittGaussValuation.gaussValuation hv' ρ (gW f w) := by
    simpa [norm_p_gaussCompletion, norm_ιB] using congrArg (‖·.2‖) h
  obtain ⟨r, hr1, hr2⟩ := exists_between (h2 ▸ mul_lt_mul_of_pos_left hε hρ)
  lift r to ℝ≥0 using (NNReal.coe_nonneg _).trans hr1.le
  have hr1 := NNReal.coe_lt_coe.1 hr1
  obtain ⟨I, hI⟩ := NNReal.exists_pow_lt_of_lt_one (zero_le.trans_lt hr1) ρ.2.2
  have digit (i) : ∀ᶠ n in 𝒰, WittGaussValuation.gaussTerm v ρ (w n) i < r := by
    have : WittGaussValuation.teichmullerCoeff (gW f w) i = f fun n => WittGaussValuation.teichmullerCoeff (w n) i := by
      rw [WittGaussValuation.teichmullerCoeff, RingEquiv.symm_apply_eq, coeff_wittUltralimitHom, iterateFrobeniusEquiv_def,
        ← map_pow]
      congr 1
      ext1 n
      exact ((iterateFrobeniusEquiv S p i).apply_symm_apply _).symm
    refine ((hf _).mul_const _).eventually_lt_const ?_
    rw [← this]
    exact (WittGaussValuation.gaussTerm_le hv' ρ _ i).trans_lt hr1
  filter_upwards [(eventually_all_finset (Finset.range I)).2 fun i _ => digit i] with n hn
  refine lt_of_mul_lt_mul_left ((h1 n).trans_lt (lt_of_le_of_lt ?_ hr2)) hρ.le
  refine NNReal.coe_le_coe.2 ((WittGaussValuation.gaussValuation_le_iff hv ρ).2 fun i => ?_)
  rcases lt_or_ge i I with hi | hi
  · exact (hn i (Finset.mem_range.2 hi)).le
  · exact (WittGaussValuation.gaussTerm_le_pow hv ρ.2.2 _ i).trans
      ((pow_le_pow_of_le_one zero_le ρ.2.2.le hi).trans hI.le)

include hv hv' in
theorem isUnit_wittUltralimitHom {ξ : WittVector p S} (h0 : ξ.coeff 0 ≠ 0) {s : ℕ → WittVector p S}
    (hs : ∀ n, frobenius^[n] (s n) = ξ) : IsUnit (gW f s) := by
  obtain ⟨y, hy⟩ : IsUnit ((gW f s).coeff 0) := by
    refine hv'.isUnit_of_one' ((hv'.map_le_one _).eq_of_not_lt fun h => ?_)
    obtain ⟨m, hm⟩ := NNReal.exists_pow_lt_of_lt_one (a := v (algebraMap _ _ (ξ.coeff 0)))
      (pos_iff_ne_zero.2 (by simpa using (map_ne_zero_iff _ hv.hom_inj).2 h0)) h
    rw [coeff_wittUltralimitHom] at hm
    obtain ⟨n, h1, h2⟩ := ((((hf _).pow m).eventually_lt_const hm).and
      (Nat.hyperfilter_le_atTop (eventually_ge_atTop m))).exists
    rw [← hs n, iterate_frobenius_coeff, map_pow, map_pow] at h1
    exact h1.not_ge (pow_le_pow_of_le_one zero_le (hv.map_le_one _)
      (h2.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le))
  refine isUnit_of_mul_isUnit_left (y := teichmuller p y⁻¹.1)
    (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (IsAdicComplete.le_jacobson_bot _
      ((mem_span_p_iff_coeff_zero_eq_zero _).2 ?_)))
  rw [← constantCoeff_apply, map_sub, map_mul, map_one, constantCoeff_apply, ← hy]
  simp

theorem Near.norm_lt {r : ℝ} (h : Near hv hv' f ε x x') (hx : ‖x'‖ < r) (hε : ε ≤ r) :
    ∀ᶠ n in 𝒰, ‖x n‖ < r := by
  obtain ⟨τ, hτ, h1, h2⟩ := h
  have : ‖τ.2‖ < r := by
    simpa using norm_add_lt hx ((norm_sub_rev _ _).trans_lt (h1.trans_le hε))
  filter_upwards [h2, eventually_norm_lt hf hτ this] with n h3 h4
  simpa using norm_add_lt (h3.trans_le hε) h4

theorem Near.mul {c : ℝ} (h : Near hv hv' f ε x x') (h' : Near hv hv' f ε y y') (hx : ‖x'‖ < c)
    (hy : ‖y'‖ < c) (hε : ε ≤ c) : Near hv hv' f (c * ε) (x * y) (x' * y') := by
  have hy' := h'.norm_lt hf hy hε
  obtain ⟨τ, hτ, h1, h2⟩ := h
  obtain ⟨σ, hσ, h3, h4⟩ := h'
  have hτ2 : ‖τ.2‖ < c := by
    simpa using norm_add_lt hx ((norm_sub_rev _ _).trans_lt (h1.trans_le hε))
  have key {A : Type} [NormedCommRing A] [IsUltrametricDist A] {a b s t : A} (h1 : ‖a - s‖ < ε)
      (h2 : ‖b - t‖ < ε) (h3 : ‖s‖ < c) (h4 : ‖b‖ < c) : ‖a * b - s * t‖ < c * ε := by
    rw [show a * b - s * t = b * (a - s) + s * (b - t) by ring]
    exact norm_add_lt ((norm_mul_le _ _).trans_lt (by gcongr)) ((norm_mul_le _ _).trans_lt (by gcongr))
  refine ⟨τ * σ, mul_mem hτ hσ, key h1 h3 hτ2 hy, ?_⟩
  filter_upwards [h2, h4, eventually_norm_lt hf hτ hτ2, hy'] with n using key

variable (hm : ∀ s : S', v' (algebraMap _ _ s) < 1 →
  ∃ x : ℕ → S, (∀ n, v (algebraMap _ _ (x n)) < 1) ∧ f x = s)
include hm

omit hf in
theorem exists_pair_near (hx : x' ∈ Bpp p hv' ρ ⊤) (hε : 0 < ε) :
    ∃ τ ∈ Pairs p hv ρ hv' f, ‖x' - τ.2‖ < ε ∧ ∀ n, τ.1 n ∈ Bpp p hv ρ ⊤ := by
  obtain ⟨y, ⟨k, a, ha, hy⟩, h⟩ := Metric.mem_closure_iff.1 hx ε hε
  choose s hs using fun i => hm _ (ha i).2
  let w (n) : WittVector p S := mk p fun i => s i n
  refine ⟨(fun n => ((pB p hv ρ ^ k)⁻¹ : (B)ˣ) * ιB p hv ρ (w n), y), ⟨k, w, Prod.ext
    (funext fun _ => Units.mul_inv_cancel_left (pB p hv ρ ^ k) _) (hy.trans ?_)⟩,
    dist_eq_norm x' y ▸ h, fun n => mul_mem_Bpp _ (ιB_mem_Bpp fun i => (hs i).1 n)⟩
  congr 1
  ext i
  rw [coeff_wittUltralimitHom]
  exact (hs i).2.symm

theorem exists_near_eig {h : ℕ} (hh : 0 < h) {a : ℤ} (hx : x' ∈ Bpp p hv' ρ ⊤) (he : Eig h a x')
    (hε : 0 < ε) : ∃ x : ℕ → B, Near hv hv' f ε x x' ∧ ∀ n, Eig h a (x n) := by
  rcases lt_or_ge a 0 with ha | ha
  · exact ⟨0, ⟨0, zero_mem _, by simpa [he.eq_zero ha], by simp [hε]⟩, fun _ => by simp [Eig]⟩
  lift a to ℕ using ha
  obtain ⟨c, hc⟩ := exists_solve (p := p) (hv := hv) (ρ := ρ) hh a 0
  have hc1 : 0 < |c| + 1 := by positivity
  obtain ⟨τ, hτ, h1, h2⟩ := exists_pair_near (hv := hv) hm hx (div_pos hε hc1)
  choose z hz using fun n => hc ⊤ (by simp) _ (add_mem_Bpp (mul_mem_Bpp (p ^ a) (h2 n))
    (mul_mem_Bpp (-1) (iterate_fr_mem_Bpp h (h2 n))))
  have he' : fr^[h] x' = p ^ a * x' := by simpa [Eig, pB] using he
  have small := eventually_norm_lt hf (ε := ε / (|c| + 1)) (add_mem (mul_mem (pow_mem
    (natCast_mem _ p) a) hτ) (mul_mem (neg_mem (one_mem _)) (fr_mem_pairs h hτ))) (by
      have : (p : B') ^ a * τ.2 + -1 * fr^[h] τ.2 = p ^ a * (τ.2 - x') + fr^[h] (x' - τ.2) := by
        rw [iterate_map_sub, he']
        ring
      refine (congrArg _ this).trans_lt (norm_add_lt ?_ ((norm_fr_iterate_le _ _).trans_lt h1))
      rw [← map_natCast (ιB p hv' ρ), ← map_pow, norm_mul, norm_sub_rev]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ιB_le _)).trans_lt h1)
  refine ⟨τ.1 - z, ⟨τ, hτ, h1.trans_le (div_le_self hε.le (by simp)), small.mono fun n hn => ?_⟩,
    fun n => ?_⟩
  · rw [Pi.sub_apply, sub_sub_cancel_left, norm_neg]
    rw [lt_div_iff₀' hc1] at hn
    refine (hz n).2.2.trans_lt (lt_of_le_of_lt ?_ hn)
    exact mul_le_mul_of_nonneg_right ((le_abs_self c).trans (by simp)) (norm_nonneg _)
  · have : fr^[h] (τ.1 n - z n) = p ^ a * (τ.1 n - z n) := by
      rw [iterate_map_sub]
      linear_combination (hz n).2.1
    simpa [Eig, pB] using this

end PeriodRingTheory
