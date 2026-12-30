import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat)
open SiegelFamily (Frame)

namespace ActsAux

variable {g n d : ℕ}

theorem same_trans {P Q R : Fin (n + 1) → ℂ} (h : Same P Q) (h' : Same Q R) : Same P R := by
  obtain ⟨hp, c, hc⟩ := h
  obtain ⟨-, e, he⟩ := h'
  exact ⟨hp, c * e, by rw [hc, he, smul_smul]⟩

theorem same_symm {P Q : Fin (n + 1) → ℂ} (h : Same P Q) : Same Q P := by
  obtain ⟨hp, c, hc⟩ := h
  rw [hc, smul_ne_zero_iff] at hp
  exact ⟨hp.2, c⁻¹, by rw [hc, inv_smul_smul₀ hp.1]⟩

theorem same_map (σ : Aut) {P Q : Fin (n + 1) → ℂ} (h : Same P Q) : Same (σ ∘ P) (σ ∘ Q) := by
  obtain ⟨h, c, rfl⟩ := h
  refine ⟨fun z => h (funext fun i => σ.injective ?_), σ c, funext fun i => by simp⟩
  simpa using congrFun z i

def frHom (Ω : Period g) (N : ℕ) : (HomologyBasisIndex g → ℤ) →+ E g := AddMonoidHom.mk' (fr Ω N) fun a b => by
  rw [fr, fr, fr, ← map_add]
  congr 1
  funext i
  simp [add_div]

theorem nsmul_fr (Ω : Period g) {N : ℕ} (hN : 0 < N) (a : HomologyBasisIndex g → ℤ) : N • fr Ω N a = lat Ω a := by
  have h : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [fr, lat, ← map_nsmul]
  congr 1
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ h]

theorem eq_fr (Ω : Period g) {N : ℕ} (hN : 0 < N) {a : HomologyBasisIndex g → ℤ} {w : E g} (h : N • w = lat Ω a) : w = fr Ω N a := by
  have h0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [← nsmul_fr Ω hN, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at h
  exact smul_right_injective _ h0 h

theorem fr_mul (Ω : Period g) (N : ℕ) {c : ℕ} (hc : 0 < c) (a : HomologyBasisIndex g → ℤ) : fr Ω (N * c) ((c : ℤ) • a) = fr Ω N a := by
  have h : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  rw [fr, fr]
  congr 1
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [mul_comm (c : ℝ), mul_div_mul_right _ _ h]

theorem hom_fr {Ω : Period g} {f : Mx g ℤ} {L : E g →L[ℂ] E g} (h : IsHom Ω Ω f L) (N : ℕ) (a : HomologyBasisIndex g → ℤ) :
    L (fr Ω N a) = fr Ω N (f *ᵥ a) := by
  rw [fr, fr, h]
  congr 1
  funext i
  simp only [mulVec, dotProduct, map_apply]
  push_cast
  simp only [Finset.sum_div, mul_div_assoc]

theorem dvd_iff {N : ℤ} {u u' : Mx g ℤ} : (∀ a i, N ∣ (u *ᵥ a) i - (u' *ᵥ a) i) ↔ ∀ i j, N ∣ (u - u') i j := by
  constructor
  · intro h i j
    simpa using h (Pi.single j 1) i
  · intro h a i
    rw [← Pi.sub_apply, ← sub_mulVec]
    change N ∣ ∑ j, (u - u') i j * a j
    exact Finset.dvd_sum fun j _ => (h i j).mul_right _

theorem lim_iff {ℓ : ℕ} [Fact ℓ.Prime] (m : ℕ) (ρ : Mx g ℤ_[ℓ]) (u : Mx g ℤ) :
    (∃ w, ρ = intMat ℤ_[ℓ] u + ℓ ^ m • w) ↔ ∀ i j, PadicInt.toZModPow m (ρ i j) = (u i j : ZMod (ℓ ^ m)) := by
  have key (x : ℤ_[ℓ]) (a : ℤ) : PadicInt.toZModPow m x = (a : ZMod (ℓ ^ m)) ↔ ∃ w, x = (a : ℤ_[ℓ]) + ℓ ^ m • w := by
    rw [← map_intCast (PadicInt.toZModPow (p := ℓ) m) a, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton]
    refine exists_congr fun w => ?_
    rw [sub_eq_iff_eq_add', nsmul_eq_mul, Nat.cast_pow]
  constructor
  · rintro ⟨w, rfl⟩ i j
    exact (key _ _).2 ⟨w i j, rfl⟩
  · intro h
    choose w hw using fun i j => (key _ _).1 (h i j)
    exact ⟨of w, Matrix.ext hw⟩

variable (F : Frame g n d)

theorem same_iff (v w : E g) : Same (F.θ v) (F.θ w) ↔ ∃ a, v = w + lat F.Ω a := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := F.Ω.surjective v
    obtain ⟨y, rfl⟩ := F.Ω.surjective w
    choose a ha using F.inj _ _ h
    refine ⟨a, ?_⟩
    rw [lat, ← map_add]
    congr 1
    funext i
    rw [Pi.add_apply, ← ha i, add_sub_cancel]
  · rintro ⟨a, rfl⟩
    exact ⟨F.ne _, _, funext fun i => (F.theta i).shift a w⟩

theorem same_fr {N : ℕ} (hN : 0 < N) (a b : HomologyBasisIndex g → ℤ) :
    Same (F.θ (fr F.Ω N a)) (F.θ (fr F.Ω N b)) ↔ ∀ i, (N : ℤ) ∣ a i - b i := by
  have h0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  constructor
  · intro h i
    obtain ⟨c, hc⟩ := F.inj _ _ h i
    refine ⟨c, ?_⟩
    rw [← sub_div, div_eq_iff h0, mul_comm] at hc
    exact_mod_cast hc
  · intro h
    choose c hc using h
    refine (same_iff F _ _).2 ⟨c, ?_⟩
    rw [fr, fr, lat, ← map_add]
    congr 1
    funext i
    have h1 : (a i : ℝ) - b i = N * c i := by exact_mod_cast hc i
    rw [Pi.add_apply, ← sub_eq_iff_eq_add', ← sub_div, h1, mul_div_cancel_left₀ _ h0]

variable {F} {k : Fld} {σ : Aut}

theorem conjugate_point_unique {v w w' : E g} (h : IsGaloisConjugatePoint F σ v w) (h' : IsGaloisConjugatePoint F σ v w') : Same (F.θ w) (F.θ w') :=
  same_trans (same_symm h) h'

theorem conjugate_point_of_same_left {v v' w : E g} (e : Same (F.θ v') (F.θ v)) (h : IsGaloisConjugatePoint F σ v w) : IsGaloisConjugatePoint F σ v' w :=
  same_trans (same_map σ e) h

theorem conjugate_point_zero (hF : Over k F) (hσ : Fix k σ) : IsGaloisConjugatePoint F σ 0 0 := by
  obtain ⟨w, hw⟩ := hF.ex hσ 0
  have h := hF.add hσ hw hw
  rw [add_zero] at h
  obtain ⟨a, ha⟩ := (same_iff F _ _).1 (conjugate_point_unique h hw)
  exact same_trans hw ((same_iff F _ _).2 ⟨a, by rw [zero_add, add_left_cancel ha]⟩)

def graph (hF : Over k F) (hσ : Fix k σ) : AddSubgroup (E g × E g) where
  carrier := {p | IsGaloisConjugatePoint F σ p.1 p.2}
  zero_mem' := conjugate_point_zero hF hσ
  add_mem' h h' := hF.add hσ h h'
  neg_mem' := by
    rintro ⟨v, w⟩ (h : IsGaloisConjugatePoint F σ v w)
    obtain ⟨w', hw⟩ := hF.ex hσ (-v)
    have h1 := hF.add hσ h hw
    rw [add_neg_cancel] at h1
    obtain ⟨a, ha⟩ := (same_iff F _ _).1 (conjugate_point_unique h1 (conjugate_point_zero hF hσ))
    rw [zero_add] at ha
    exact same_trans hw ((same_iff F w' (-w)).2 ⟨a, by rw [← ha, neg_add_cancel_left]⟩)

theorem acts_ex (hF : Over k F) (hσ : Fix k σ) {N : ℕ} (hN : 0 < N) : ∃ u, Acts F σ N u := by
  have h1 (a : HomologyBasisIndex g → ℤ) : ∃ b, IsGaloisConjugatePoint F σ (fr F.Ω N a) (fr F.Ω N b) := by
    obtain ⟨w, hw⟩ := hF.ex hσ (fr F.Ω N a)
    have h2 : IsGaloisConjugatePoint F σ (N • fr F.Ω N a) (N • w) := (graph hF hσ).nsmul_mem (x := (_, w)) hw N
    have h3 : IsGaloisConjugatePoint F σ (N • fr F.Ω N a) 0 :=
      conjugate_point_of_same_left ((same_iff F _ _).2 ⟨a, by rw [zero_add, nsmul_fr _ hN]⟩) (conjugate_point_zero hF hσ)
    obtain ⟨b, hb⟩ := (same_iff F _ _).1 (conjugate_point_unique h2 h3)
    rw [zero_add] at hb
    exact ⟨b, eq_fr _ hN hb ▸ hw⟩
  choose b hb using h1
  let u : Mx g ℤ := of fun i j => b (Pi.single j 1) i
  refine ⟨u, fun a => ?_⟩
  let φ : (HomologyBasisIndex g → ℤ) →+ E g × E g := (frHom F.Ω N).prod ((frHom F.Ω N).comp u.mulVecLin.toAddMonoidHom)
  have h4 : a ∈ (graph hF hσ).comap φ := by
    rw [pi_eq_sum_univ' a]
    refine sum_mem fun j _ => AddSubgroup.zsmul_mem _ ?_ _
    have h5 : u *ᵥ Pi.single j 1 = b (Pi.single j 1) := mulVec_single_one u j
    have h6 := hb (Pi.single j 1)
    rw [← h5] at h6
    exact h6
  exact h4

theorem acts_iff {N : ℕ} {u u' : Mx g ℤ} (hN : 0 < N) (h : Acts F σ N u) : Acts F σ N u' ↔ ∀ i j, (N : ℤ) ∣ (u - u') i j := by
  rw [← dvd_iff]
  exact forall_congr' fun a => by
    rw [← same_fr F hN]
    exact ⟨conjugate_point_unique (h a), same_trans (h a)⟩

theorem acts_dvd {N N' : ℕ} {u : Mx g ℤ} (hN : 0 < N') (hd : N ∣ N') (h : Acts F σ N' u) : Acts F σ N u := by
  obtain ⟨c, rfl⟩ := hd
  have hc : 0 < c := Nat.pos_of_mul_pos_left hN
  intro a
  have h1 := h ((c : ℤ) • a)
  rwa [mulVec_smul, fr_mul _ _ hc, fr_mul _ _ hc] at h1

theorem acts_mul {τ : Aut} {N : ℕ} {u v : Mx g ℤ} (h : Acts F σ N u) (h' : Acts F τ N v) : Acts F (σ * τ) N (u * v) := by
  intro a
  rw [← mulVec_mulVec]
  exact same_trans (same_map σ (h' a)) (h (v *ᵥ a))

theorem exists_endomorphism_intertwining_acts (hF : Over k F) (hσ : Fix k σ) {f : Mx g ℤ} (hf : f ∈ ends F.Ω) :
    ∃ f' ∈ ends F.Ω, ∀ N u, 0 < N → Acts F σ N u → ∀ i j, (N : ℤ) ∣ (u * f - f' * u) i j := by
  obtain ⟨L, hL⟩ := hf
  obtain ⟨f', L', hL', h⟩ := hF.nor hσ hL
  refine ⟨f', ⟨L', hL'⟩, fun N u hN hu => dvd_iff.1 fun a => ?_⟩
  have h1 := h _ _ (hu a)
  rw [hom_fr hL, hom_fr hL'] at h1
  rw [← same_fr F hN, ← mulVec_mulVec, ← mulVec_mulVec]
  exact conjugate_point_unique (hu _) h1

theorem lim_ex (hF : Over k F) (hσ : Fix k σ) (ℓ : ℕ) [hl : Fact ℓ.Prime] : ∃! ρ : Mx g ℤ_[ℓ], IsLim F σ ρ := by
  have hp (m : ℕ) : 0 < ℓ ^ m := pow_pos hl.out.pos m
  choose u hu using fun m => acts_ex hF hσ (hp m)
  have h1 (i j) (m : ℕ) : (ℓ : ℤ) ^ m ∣ u (m + 1) i j - u m i j := by
    have := (acts_iff (hp m) (acts_dvd (hp _) (pow_dvd_pow ℓ m.le_succ) (hu (m + 1)))).1 (hu m) i j
    rwa [Nat.cast_pow] at this
  have h2 (i j) : ∃ x : ℤ_[ℓ], ∀ m, PadicInt.toZModPow m x = (u m i j : ZMod (ℓ ^ m)) :=
    ⟨_, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun m => u m i j) ℓ (h1 i j)⟩
  choose ρ hρ using h2
  refine ⟨of ρ, fun m v hv => (lim_iff m _ v).2 fun i j => (hρ i j m).trans ?_, fun ρ' h => Matrix.ext fun i j =>
    PadicInt.ext_of_toZModPow.1 fun m => ((lim_iff m _ _).1 (h m _ (hu m)) i j).trans (hρ i j m).symm⟩
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((acts_iff (hp m) hv).1 (hu m) i j)

end ActsAux
open ActsAux

theorem acts : TorsionTateModuleGaloisAction := fun _ _ _ _ F hF =>
  ⟨same_iff F, fun _ _ hσ hN => acts_ex hF hσ hN, fun N a => by
      rw [one_mulVec]
      exact ⟨F.ne _, 1, (one_smul _ _).symm⟩,
    fun _ _ _ _ hN h => acts_iff hN h, fun _ _ _ _ => acts_dvd, fun _ _ _ _ _ => acts_mul,
    fun _ hσ _ hf => exists_endomorphism_intertwining_acts hF hσ hf, fun ℓ _ _ hσ => lim_ex hF hσ ℓ⟩

end AbelianMotives.ClassicalResults₂.PeriodTheorem
