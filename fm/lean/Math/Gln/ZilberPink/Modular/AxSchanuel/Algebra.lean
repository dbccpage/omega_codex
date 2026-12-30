import Mathlib
import Gln.ZilberPink.Modular.AxSchanuel.Statement
import Gln.AbelianVarieties.IsogenyEstimate.Multiplicity.Global
import Gln.AbelianVarieties.IsogenyEstimate.Multiplicity.DeterminantNonvanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.S

namespace LieBracketDerivationAlgebra

section Lie

variable {C : Type} [Field C] [CharZero C]

theorem all_of_basis (P : (Fin 3 → C) → Prop) (hadd : ∀ p q, P p → P q → P (p + q))
    (hsmul : ∀ (t : C) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact hadd _ _ (hadd _ _ (hsmul _ _ h0) (hsmul _ _ h1)) (hsmul _ _ h2)

theorem bracket_zero_right₂ (p : Fin 3 → C) : br p 0 = 0 := by
  ext j; fin_cases j <;> simp [br]

theorem bracket_zero_left₂ (p : Fin 3 → C) : br 0 p = 0 := by
  ext j; fin_cases j <;> simp [br]

theorem bracket_basis_zero_one₂ : br (![1, 0, 0] : Fin 3 → C) ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [br]

theorem half_smul_bracket_basis_zero_two : (1 / 2 : C) • br (![1, 0, 0] : Fin 3 → C) ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [br]

theorem neg_smul_bracket_basis_two_one : (-1 : C) • br (![0, 0, 1] : Fin 3 → C) ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [br]

theorem neg_half_smul_bracket_basis_two_zero : (-1 / 2 : C) • br (![0, 0, 1] : Fin 3 → C) ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [br]

theorem ideal_all (P : (Fin 3 → C) → Prop) (hadd : ∀ p q, P p → P q → P (p + q))
    (hsmul : ∀ (t : C) p, P p → P (t • p)) (hbr : ∀ r p, P p → P (br r p)) (p : Fin 3 → C)
    (hp : P p) (hne : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply hne; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : C) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact hsmul _ _ hp
      · have e : ((p 1)⁻¹ : C) • br ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [br, h1, h2]
        rw [← e]; exact hsmul _ _ (hbr _ _ hp)
    · have e : ((2 * p 2)⁻¹ : C) • br ![1, 0, 0] (br ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [br] <;> field_simp
      rw [← e]; exact hsmul _ _ (hbr _ _ (hbr _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← neg_half_smul_bracket_basis_two_zero]; exact hsmul _ _ (hbr _ _ he0)
  have he2 : P ![0, 0, 1] := by
    rw [← neg_smul_bracket_basis_two_one]; exact hsmul _ _ (hbr _ _ he1)
  exact all_of_basis P hadd hsmul he0 he1 he2

variable {ι : Type}

theorem theta_of (h : Submodule C (ι → Fin 3 → C)) (hbr : ∀ u ∈ h, ∀ v ∈ h, brT u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) (i k : ι)
    (hker : ∀ u ∈ h, u i = 0 → u k = 0) :
    ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
      (∀ p q, θ (br p q) = br (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i) := by
  choose F hFg hFi using fun p => hsurj i p
  have key : ∀ u ∈ h, F (u i) k = u k := by
    intro u hu
    have hd := h.sub_mem (hFg (u i)) hu
    have := hker _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → C) →ₗ[C] (Fin 3 → C) :=
    { toFun := fun p => F p k
      map_add' := fun p q => by
        have := key _ (h.add_mem (hFg p) (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (h.smul_mem t (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p k := fun _ => rfl
  have hsurjL : Function.Surjective L := by
    intro q
    obtain ⟨u, hu, huk⟩ := hsurj k q
    exact ⟨u i, by rw [hL, key u hu, huk]⟩
  have hinjL : Function.Injective L := LinearMap.injective_iff_surjective.mpr hsurjL
  have hbij : Function.Bijective L := ⟨hinjL, hsurjL⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p q => ?_, fun u hu => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (hbr _ (hFg p) _ (hFg q))
    simp only [brT, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key u hu).symm

theorem top_of_pairs [Fintype ι] (h : Submodule C (ι → Fin 3 → C))
    (hbr : ∀ u ∈ h, ∀ v ∈ h, brT u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q)
    (hN : ∀ i k : ι, i ≠ k → ∃ u ∈ h, u i = 0 ∧ u k ≠ 0) : h = ⊤ := by
  classical
  have stepA : ∀ a b : ι, a ≠ b → ∀ p, ∃ u ∈ h, u a = 0 ∧ u b = p := by
    intro a b hab
    obtain ⟨u0, hu0, hu0a, hu0b⟩ := hN a b hab
    refine ideal_all (fun q => ∃ u ∈ h, u a = 0 ∧ u b = q) ?_ ?_ ?_ (u0 b)
      ⟨u0, hu0, hu0a, rfl⟩ hu0b
    · rintro p q ⟨u, hu, ha, hb⟩ ⟨u', hu', ha', hb'⟩
      exact ⟨u + u', h.add_mem hu hu', by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨u, hu, ha, hb⟩
      exact ⟨t • u, h.smul_mem t hu, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨u, hu, ha, hb⟩
      obtain ⟨w, hw, hwb⟩ := hsurj b r
      refine ⟨brT w u, hbr _ hw _ hu, ?_, ?_⟩
      · simp only [brT, ha, bracket_zero_right₂]
      · simp only [brT, hb, hwb]
  have stepB : ∀ (A : Finset ι) (b : ι), b ∉ A → ∀ p, ∃ u ∈ h, u b = p ∧ ∀ a ∈ A, u a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨u, hu, hb⟩ := hsurj b p
      exact ⟨u, hu, hb, by simp⟩
    | @insert a A haA ih =>
      intro b hb
      have hba : b ≠ a := fun e => hb (e ▸ Finset.mem_insert_self _ _)
      have hbA : b ∉ A := fun e => hb (Finset.mem_insert_of_mem e)
      have key : ∀ r q, ∃ u ∈ h, u b = br r q ∧ ∀ x ∈ insert a A, u x = 0 := by
        intro r q
        obtain ⟨w, hw, hwb, hwA⟩ := ih b hbA r
        obtain ⟨z, hz, hza, hzb⟩ := stepA a b (Ne.symm hba) q
        refine ⟨brT w z, hbr _ hw _ hz, by simp only [brT, hwb, hzb], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [brT, hza, bracket_zero_right₂]
        · simp only [brT, hwA x hx, bracket_zero_left₂]
      refine all_of_basis (fun q => ∃ u ∈ h, u b = q ∧ ∀ x ∈ insert a A, u x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨u, hu, hb1, hb2⟩ ⟨u', hu', hb1', hb2'⟩
        exact ⟨u + u', h.add_mem hu hu', by simp [hb1, hb1'],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨u, hu, hb1, hb2⟩
        exact ⟨t • u, h.smul_mem t hu, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨u, hu, hb1.trans bracket_basis_zero_one₂, hb2⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, half_smul_bracket_basis_zero_two],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, neg_smul_bracket_basis_two_one],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  rw [eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  refine h.sum_mem fun b _ => ?_
  obtain ⟨u, hu, hb, hz⟩ := stepB (Finset.univ.erase b) b (by simp) (v b)
  have e : u = Pi.single b (v b) := by
    funext x
    by_cases hx : x = b
    · subst hx; simp [hb]
    · rw [hz x (by simp [hx]), Pi.single_eq_of_ne hx]
  rw [← e]; exact hu

end Lie

end LieBracketDerivationAlgebra

theorem S6_holds : ZilberPinkModular.S.S6 := by
  intro C _ _ ι _ h hbr hne hsurj
  classical
  by_contra hcon
  apply hne
  refine LieBracketDerivationAlgebra.top_of_pairs h hbr hsurj fun i k hik => ?_
  by_contra hno
  push_neg at hno
  exact hcon ⟨i, k, hik, LieBracketDerivationAlgebra.theta_of h hbr hsurj i k hno⟩

end ZilberPinkModular.S

namespace ZilberPinkModular.S

namespace LieBracketDerivationAlgebra

section Omega

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem emb_apply (u : ι → Fin 3 → C) (i : ι) (j : Fin 3) :
    emb C K ι u i j = algebraMap C K (u i j) := rfl

theorem omega_zero (h3f : S3f) (t l s r : K) : omega (C := C) t l s r 0 = 0 := by
  have e := h3f C K t l s r 1 0 0
  simpa using e

def omL (h3f : S3f) (t l s r : ι → K) : Derivation C K K →ₗ[K] (ι → Fin 3 → K) where
  toFun δ := omegaT t l s r δ
  map_add' δ δ' := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) 1 δ δ'
    simpa [omegaT] using e
  map_smul' f δ := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) f δ 0
    simpa [omegaT, omega_zero h3f] using e

theorem omegaLinear_apply (h3f : S3f) (t l s r : ι → K) (δ : Derivation C K K) :
    omL h3f t l s r δ = omegaT t l s r δ := rfl

theorem U_eq (h3f : S3f) (t l s r : ι → K) :
    DerivationFormSpan C t l s r = LinearMap.range (omL (C := C) h3f t l s r) := by
  unfold DerivationFormSpan
  rw [show Set.range (omegaT (C := C) t l s r) = Set.range (omL (C := C) h3f t l s r) from rfl,
    ← LinearMap.coe_range, Submodule.span_eq]

theorem mem_U (h3f : S3f) (t l s r : ι → K) (v : ι → Fin 3 → K) :
    v ∈ DerivationFormSpan C t l s r ↔ ∃ δ : Derivation C K K, omegaT t l s r δ = v := by
  rw [U_eq h3f]; rfl

theorem bracket_algebraMap (u v : Fin 3 → C) :
    br (fun j => algebraMap C K (u j)) (fun j => algebraMap C K (v j)) =
      fun j => algebraMap C K (br u v j) := by
  funext j; fin_cases j <;> simp [br, map_ofNat]

theorem span_emb_top [Fintype ι] : Submodule.span K (Set.range (emb C K ι)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro v _
  have e : v = ∑ i, ∑ j : Fin 3, v i j • emb C K ι (fun a b => if a = i ∧ b = j then (1 : C) else 0) := by
    funext a b
    simp [emb_apply, Finset.sum_apply, ite_and, apply_ite (algebraMap C K), Finset.sum_ite_eq]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem omegaT_eq_zero_of_mem_derivations (h3a : S3a) {t l s r : ι → K} {Ds : Set (Derivation C K K)}
    (hs : Std C K ι t l s r Ds) (D : Derivation C K K) (hD : D ∈ Ds) :
    omegaT t l s r D = 0 := by
  funext i
  obtain ⟨e1, e2, e3⟩ := hs.eqs D hD i
  exact h3a C K (t i) (l i) (s i) (r i) D (hs.s_ne i) e1 e2 e3

end Omega

end LieBracketDerivationAlgebra

open LieBracketDerivationAlgebra in
theorem S4a_of (h1b2 : DerivationsFinrankLeTrdeg) (h3a : S3a) (h3f : S3f) : S4a := by
  intro C K _ _ _ _ _ _ ι _ t l s r Ds hs hr hU
  obtain ⟨hfin, hle⟩ := h1b2 C K hs.fg
  obtain ⟨D, hD, hD0⟩ := hs.ne
  set ω := omL (C := C) h3f t l s r
  have hsurj : LinearMap.range ω = ⊤ := by rw [← U_eq h3f]; exact hU
  have hker : LinearMap.ker ω ≠ ⊥ := by
    intro hb
    apply hD0
    have : D ∈ LinearMap.ker ω := omegaT_eq_zero_of_mem_derivations h3a hs D hD
    rw [hb] at this
    exact this
  have hrn := LinearMap.finrank_range_add_finrank_ker ω
  rw [hsurj, finrank_top] at hrn
  have hpos : 0 < Module.finrank K (LinearMap.ker ω) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact hker (Submodule.finrank_eq_zero.mp h0)
  have hdim : Module.finrank K (ι → Fin 3 → K) = Fintype.card ι * 3 := by
    simp [Module.finrank_pi_fintype]
  have h1 : ((Module.finrank K (Derivation C K K) : ℕ) : ℕ∞) ≤ 3 * (Fintype.card ι : ℕ∞) :=
    hle.trans hr
  have h2 : Module.finrank K (Derivation C K K) ≤ 3 * Fintype.card ι := by exact_mod_cast h1
  omega

open LieBracketDerivationAlgebra in
theorem S4d_of (h4a : S4a) : S4d := by
  intro C K _ _ _ _ _ _ ι _ t l s r Ds hs hr htop
  apply h4a C K ι t l s r Ds hs hr
  rw [eq_top_iff, ← span_emb_top (C := C) (K := K) (ι := ι)]
  rw [Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  have : u ∈ hC C t l s r := by rw [htop]; trivial
  exact this

open LieBracketDerivationAlgebra in
theorem S4c_of (h3b : S3b) (h3f : S3f) : S4c := by
  intro C K _ _ _ _ _ _ ι _ t l s r Ds hs u hu v hv
  have hu' : emb C K ι u ∈ DerivationFormSpan C t l s r := hu
  have hv' : emb C K ι v ∈ DerivationFormSpan C t l s r := hv
  rw [mem_U h3f] at hu' hv'
  obtain ⟨δ, hδ⟩ := hu'
  obtain ⟨δ', hδ'⟩ := hv'
  show emb C K ι (brT u v) ∈ DerivationFormSpan C t l s r
  rw [mem_U h3f]
  refine ⟨⁅δ, δ'⁆, ?_⟩
  funext i
  have e := h3b C K (t i) (l i) (s i) (r i) δ δ' (hs.s_ne i) (hs.l_ne_zero i) (hs.l_ne_one i)
  have e1 : omega (t i) (l i) (s i) (r i) δ = fun j => algebraMap C K (u i j) :=
    congrFun hδ i
  have e2 : omega (t i) (l i) (s i) (r i) δ' = fun j => algebraMap C K (v i j) :=
    congrFun hδ' i
  show omega (t i) (l i) (s i) (r i) ⁅δ, δ'⁆ = fun j => algebraMap C K (br (u i) (v i) j)
  rw [e, e1, e2, bracket_algebraMap]
  funext j
  simp

end ZilberPinkModular.S

namespace ZilberPinkModular.S

namespace LieBracketDerivationAlgebra

section Stable

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

def dv (D : Derivation C K K) (v : ι → Fin 3 → K) : ι → Fin 3 → K := fun i j => D (v i j)

theorem U_stable (h3a : S3a) (h3b : S3b) (h3f : S3f) {t l s r : ι → K}
    {Ds : Set (Derivation C K K)} (hs : Std C K ι t l s r Ds) (D : Derivation C K K) (hD : D ∈ Ds)
    (v : ι → Fin 3 → K) (hv : v ∈ DerivationFormSpan C t l s r) : dv D v ∈ DerivationFormSpan C t l s r := by
  rw [mem_U h3f] at hv ⊢
  obtain ⟨δ', rfl⟩ := hv
  refine ⟨⁅D, δ'⁆, ?_⟩
  have h0 := omegaT_eq_zero_of_mem_derivations h3a hs D hD
  funext i
  have e := h3b C K (t i) (l i) (s i) (r i) D δ' (hs.s_ne i) (hs.l_ne_zero i) (hs.l_ne_one i)
  have e0 : omega (t i) (l i) (s i) (r i) D = 0 := congrFun h0 i
  show omega (t i) (l i) (s i) (r i) ⁅D, δ'⁆ = fun j => D (omega (t i) (l i) (s i) (r i) δ' j)
  rw [e, e0, bracket_zero_left₂]
  funext j
  simp

theorem U_le_span (h3a : S3a) (h3b : S3b) (h3f : S3f) [Fintype ι] {t l s r : ι → K}
    {Ds : Set (Derivation C K K)} (hs : Std C K ι t l s r Ds) :
    DerivationFormSpan C t l s r ≤ Submodule.span K (emb C K ι '' (hC C t l s r : Set (ι → Fin 3 → C))) := by
  classical
  set V := DerivationFormSpan C t l s r
  set W := Submodule.span K (emb C K ι '' (hC C t l s r : Set (ι → Fin 3 → C)))
  let supp : (ι → Fin 3 → K) → Finset (ι × Fin 3) :=
    fun v => Finset.univ.filter fun p => v p.1 p.2 ≠ 0
  have msupp : ∀ v p, p ∈ supp v ↔ v p.1 p.2 ≠ 0 := fun v p => by simp [supp]
  have exsupp : ∀ v : ι → Fin 3 → K, v ≠ 0 → ∃ p, p ∈ supp v := by
    intro v hv0
    by_contra hno
    push_neg at hno
    apply hv0
    funext i j
    by_contra hne
    exact hno (i, j) ((msupp v (i, j)).mpr hne)
  suffices H : ∀ n : ℕ, ∀ v ∈ V, (supp v).card ≤ n → v ∈ W from fun v hv => H _ v hv le_rfl
  intro n
  induction n with
  | zero =>
    intro v _ hc
    have : v = 0 := by
      by_contra hv0
      obtain ⟨p, hp⟩ := exsupp v hv0
      have := Finset.card_pos.mpr ⟨_, hp⟩
      omega
    rw [this]; exact W.zero_mem
  | succ n ih =>
    intro v hv hc
    by_cases hA : ∃ w ∈ V, w ≠ 0 ∧ supp w ⊆ supp v ∧ (supp w).card < (supp v).card
    · obtain ⟨w, hwV, hw0, hws, hwc⟩ := hA
      have hwW : w ∈ W := ih w hwV (by omega)
      obtain ⟨p, hp⟩ := exsupp w hw0
      have hwp : w p.1 p.2 ≠ 0 := (msupp w p).mp hp
      set c := v p.1 p.2 / w p.1 p.2 with hc_def
      have hv' : v - c • w ∈ V := V.sub_mem hv (V.smul_mem c hwV)
      have hsub : supp (v - c • w) ⊆ (supp v).erase p := by
        intro q hq
        rw [msupp] at hq
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro hqp
          apply hq
          rw [hqp]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc_def, div_mul_cancel₀ _ hwp,
            sub_self]
        · rw [msupp]
          intro hvq
          apply hq
          have hwq : w q.1 q.2 = 0 := by
            by_contra hne
            exact (msupp v q).mp (hws ((msupp w q).mpr hne)) hvq
          simp [hvq, hwq]
      have hcard : (supp (v - c • w)).card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (hws hp)] at h1
        omega
      have := W.add_mem (ih _ hv' hcard) (W.smul_mem c hwW)
      simpa using this
    · by_cases hv0 : v = 0
      · rw [hv0]; exact W.zero_mem
      obtain ⟨p, hp⟩ := exsupp v hv0
      have hvp : v p.1 p.2 ≠ 0 := (msupp v p).mp hp
      set u := (v p.1 p.2)⁻¹ • v with hu_def
      have huV : u ∈ V := V.smul_mem _ hv
      have hup : u p.1 p.2 = 1 := by simp [hu_def, hvp]
      have hconst : ∀ D ∈ Ds, dv D u = 0 := by
        intro D hD
        by_contra hne
        have hsubD : supp (dv D u) ⊆ supp v := by
          intro q hq
          rw [msupp] at hq
          rw [msupp]
          intro hvq
          apply hq
          simp [dv, hu_def, hvq]
        apply hA
        refine ⟨dv D u, U_stable h3a h3b h3f hs D hD u huV, hne, hsubD, ?_⟩
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset hsubD]
        refine ⟨p, hp, ?_⟩
        rw [msupp]
        simp [dv, hup]
      have hker : ∀ (i : ι) (j : Fin 3), ∃ c : C, algebraMap C K c = u i j := by
        intro i j
        refine hs.ker (u i j) fun D hD => ?_
        have := congrFun (congrFun (hconst D hD) i) j
        simpa [dv] using this
      choose c hc using hker
      have hcu : emb C K ι c = u := by funext i j; exact hc i j
      have hcH : c ∈ hC C t l s r := by
        show emb C K ι c ∈ V
        rw [hcu]; exact huV
      have hvu : v = v p.1 p.2 • emb C K ι c := by
        rw [hcu, hu_def, smul_smul, mul_inv_cancel₀ hvp, one_smul]
      rw [hvu]
      exact W.smul_mem _ (Submodule.subset_span ⟨c, hcH, rfl⟩)

end Stable

end LieBracketDerivationAlgebra

open LieBracketDerivationAlgebra in
theorem S4b_of (h3a : S3a) (h3b : S3b) (h3f : S3f) : S4b := by
  intro C K _ _ _ _ _ _ ι _ t l s r Ds hs
  apply le_antisymm
  · exact U_le_span h3a h3b h3f hs
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact hu

end ZilberPinkModular.S

namespace ZilberPinkModular.S

namespace LieBracketDerivationAlgebra

section S7mat

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem bracket_add_left (p p' q : Fin 3 → K) : br (p + p') q = br p q + br p' q := by
  funext j; fin_cases j <;> simp [br] <;> ring

theorem bracket_smul_left (c : K) (p q : Fin 3 → K) : br (c • p) q = c • br p q := by
  funext j; fin_cases j <;> simp [br] <;> ring

theorem bracket_add_right (p q q' : Fin 3 → K) : br p (q + q') = br p q + br p q' := by
  funext j; fin_cases j <;> simp [br] <;> ring

theorem bracket_smul_right (c : K) (p q : Fin 3 → K) : br p (c • q) = c • br p q := by
  funext j; fin_cases j <;> simp [br] <;> ring

def brB : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K br bracket_add_left bracket_smul_left bracket_add_right bracket_smul_right

theorem bracketBilinear_apply (p q : Fin 3 → K) : brB p q = br p q := rfl

noncomputable def thK (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : Matrix (Fin 3) (Fin 3) K :=
  (LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K)

theorem thK_mulVec_map (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (q : Fin 3 → C) :
    thK (K := K) θ *ᵥ (fun j => algebraMap C K (q j)) = fun j => algebraMap C K (θ q j) := by
  funext j
  show ((LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K) *ᵥ (algebraMap C K ∘ q)) j = _
  rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

theorem single_alg (a : Fin 3) :
    (Pi.single a (1 : K) : Fin 3 → K) = fun j => algebraMap C K ((Pi.single a (1 : C) : Fin 3 → C) j) := by
  funext j
  by_cases h : j = a
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem derivation_bracket₂ (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (br p q) = br (θ p) (θ q))
    (p q : Fin 3 → K) : br (thK θ *ᵥ p) (thK θ *ᵥ q) = thK θ *ᵥ br p q := by
  have key : (brB (K := K)).compl₁₂ (thK (K := K) θ).mulVecLin (thK (K := K) θ).mulVecLin =
      (brB (K := K)).compr₂ (thK (K := K) θ).mulVecLin := by
    refine LinearMap.ext_basis (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) fun a b => ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
      Pi.basisFun_apply, bracketBilinear_apply]
    rw [single_alg (C := C) a, single_alg (C := C) b, thK_mulVec_map, thK_mulVec_map, bracket_algebraMap,
      bracket_algebraMap, thK_mulVec_map, hθ]
  have := LinearMap.congr_fun₂ key p q
  simpa only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
    bracketBilinear_apply] using this

theorem adMat_mulVec (p x : Fin 3 → K) : adMat p *ᵥ x = br p x := by
  funext j
  fin_cases j <;> simp [adMat, br, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem ad_th (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (br p q) = br (θ p) (θ q))
    (q : Fin 3 → K) : adMat (thK θ *ᵥ q) * thK θ = thK θ * adMat q := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adMat_mulVec, adMat_mulVec, derivation_bracket₂ θ hθ]

theorem map_mul_der (δ : Derivation C K K) (X Y : Matrix (Fin 3) (Fin 3) K) :
    (X * Y).map δ = X.map δ * Y + X * Y.map δ := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem map_thK (δ : Derivation C K K) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) :
    (thK (K := K) θ).map δ = 0 := by
  ext a b
  simp [thK]

theorem map_one_der (δ : Derivation C K K) : (1 : Matrix (Fin 3) (Fin 3) K).map δ = 0 := by
  ext a b
  by_cases h : a = b <;> simp [h]

noncomputable def schwarzianTransitionMatrix {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (t s r : ι → K) (i k : ι) :
    Matrix (Fin 3) (Fin 3) K :=
  SchwarzianVectorFieldMatrix (t k) (s k) (r k) * thK θ * (SchwarzianVectorFieldMatrix (t i) (s i) (r i))⁻¹

theorem psi_der (h3c : S3c) (h3e : S3e) {ι : Type} [Fintype ι] {t l s r : ι → K}
    {Ds : Set (Derivation C K K)} (hs : Std C K ι t l s r Ds)
    (hU : DerivationFormSpan C t l s r = Submodule.span K (emb C K ι '' (hC C t l s r : Set (ι → Fin 3 → C))))
    (i k : ι) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (br p q) = br (θ p) (θ q))
    (hθk : ∀ u ∈ hC C t l s r, u k = θ (u i)) (δ : Derivation C K K) :
    (schwarzianTransitionMatrix θ t s r i k).map δ =
      δ (l k) • (IsogenyEstimate.M.BracketMatrixAtPoint (l k) * schwarzianTransitionMatrix θ t s r i k) - δ (l i) • (schwarzianTransitionMatrix θ t s r i k * IsogenyEstimate.M.BracketMatrixAtPoint (l i)) := by
  have hL1 : ∀ v ∈ DerivationFormSpan C t l s r, v k = thK θ *ᵥ v i := by
    intro v hv
    rw [hU] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      show (fun j => algebraMap C K (u k j)) = thK θ *ᵥ (fun j => algebraMap C K (u i j))
      rw [hθk u hu, thK_mulVec_map]
    | zero => simp
    | add x y _ _ hx hy => rw [Pi.add_apply, Pi.add_apply, hx, hy, Matrix.mulVec_add]
    | smul a x _ hx => rw [Pi.smul_apply, Pi.smul_apply, hx, Matrix.mulVec_smul]
  have hωk : omega (t k) (l k) (s k) (r k) δ = thK θ *ᵥ omega (t i) (l i) (s i) (r i) δ :=
    hL1 _ (Submodule.subset_span ⟨δ, rfl⟩)
  have hdet : IsUnit (SchwarzianVectorFieldMatrix (t i) (s i) (r i)).det := by
    rw [h3c K (t i) (s i) (r i) (hs.s_ne i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hMN := Matrix.mul_nonsing_inv _ hdet
  have hNM := Matrix.nonsing_inv_mul _ hdet
  set Mi := SchwarzianVectorFieldMatrix (t i) (s i) (r i) with hMi
  set Mk := SchwarzianVectorFieldMatrix (t k) (s k) (r k) with hMk
  set Ni := Mi⁻¹ with hNi
  set Th := thK (K := K) θ with hTh
  have hNd : Ni.map δ = -(Ni * (Mi.map δ * Ni)) := by
    have e := map_mul_der δ Mi Ni
    rw [hMN, map_one_der] at e
    have e2 : Ni * (Mi.map δ * Ni + Mi * Ni.map δ) = 0 := by rw [← e, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc Ni Mi, hNM, Matrix.one_mul] at e2
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact e2
  have hi := h3e C K (t i) (l i) (s i) (r i) δ (hs.s_ne i) (hs.l_ne_zero i) (hs.l_ne_one i)
  have hk := h3e C K (t k) (l k) (s k) (r k) δ (hs.s_ne k) (hs.l_ne_zero k) (hs.l_ne_one k)
  rw [hωk] at hk
  rw [← hMi] at hi
  rw [← hMk] at hk
  have hcomm := ad_th θ hθ (omega (t i) (l i) (s i) (r i) δ)
  have hcomm' : ∀ X : Matrix (Fin 3) (Fin 3) K,
      adMat (Th *ᵥ omega (t i) (l i) (s i) (r i) δ) * (Th * X) =
        Th * (adMat (omega (t i) (l i) (s i) (r i) δ) * X) := by
    intro X; rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have hNM' : ∀ X : Matrix (Fin 3) (Fin 3) K, Ni * (Mi * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hNM, Matrix.one_mul]
  show (Mk * Th * Ni).map δ = δ (l k) • (IsogenyEstimate.M.BracketMatrixAtPoint (l k) * (Mk * Th * Ni)) -
    δ (l i) • (Mk * Th * Ni * IsogenyEstimate.M.BracketMatrixAtPoint (l i))
  rw [map_mul_der, map_mul_der, map_thK, hNd, hk, hi]
  simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_neg, hcomm', hNM', hMN, Matrix.mul_one]
  abel

end S7mat

end LieBracketDerivationAlgebra

end ZilberPinkModular.S

namespace ZilberPinkModular.S

namespace LieBracketDerivationAlgebra

section S7field

open Matrix

theorem fg_tower {C L K : Type} [Field C] [Field L] [Field K] [Algebra C L] [Algebra C K]
    [Algebra L K] [IsScalarTower C L K] (h : (⊤ : IntermediateField C K).FG) :
    (⊤ : IntermediateField L K).FG := by
  haveI : Algebra.EssFiniteType C K := IntermediateField.fg_top_iff.mp h
  haveI : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp C L K
  exact IntermediateField.fg_top L K

theorem fin_of_alg {L K : Type} [Field L] [Field K] [Algebra L K]
    (hfg : (⊤ : IntermediateField L K).FG) (halg : Algebra.IsAlgebraic L K) : Module.Finite L K := by
  obtain ⟨T, hT⟩ := hfg
  haveI : FiniteDimensional L (IntermediateField.adjoin L (T : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq hT).trans IntermediateField.topEquiv).toLinearEquiv

theorem alg_transfer {C K : Type} [Field C] [Field K] [Algebra C K] {kap : IntermediateField C K}
    (E1 : IntermediateField C K) (L' : IntermediateField kap K) (hle : ∀ y ∈ E1, y ∈ L')
    [Algebra.IsAlgebraic E1 K] : Algebra.IsAlgebraic L' K := by
  let f : E1 →+* L' :=
    { toFun := fun y => ⟨y.1, hle y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  letI : Algebra E1 L' := f.toAlgebra
  haveI : IsScalarTower E1 L' K := IsScalarTower.of_algebraMap_eq fun y => rfl
  exact Algebra.IsAlgebraic.extendScalars (R := E1)
    (fun a b hab => Subtype.ext (congrArg Subtype.val hab :))

theorem basis_kap {C K : Type} [Field C] [Field K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) :
    ∃ kap : IntermediateField C K, A \ {x} ⊆ kap ∧ Transcendental kap x ∧
      Module.Finite (IntermediateField.adjoin kap {x}) K ∧ (⊤ : IntermediateField kap K).FG := by
  obtain ⟨B, hAB, hB⟩ := exists_isTranscendenceBasis_superset hA
  have hxB : x ∈ B := hAB hx
  refine ⟨IntermediateField.adjoin C (B \ {x}), ?_, ?_, ?_, fg_tower hfg⟩
  · exact fun y hy => IntermediateField.subset_adjoin C _ ⟨hAB hy.1, hy.2⟩
  · rw [IntermediateField.transcendental_adjoin_iff]
    have h1 := hB.1.transcendental_adjoin (s := {b : B | b.1 ≠ x}) (i := ⟨x, hxB⟩) (by simp)
    have hset : (Subtype.val '' {b : B | b.1 ≠ x} : Set K) = B \ {x} := by
      ext y
      constructor
      · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩
      · rintro ⟨hyB, hyx⟩; exact ⟨⟨y, hyB⟩, hyx, rfl⟩
    rw [hset] at h1
    exact h1
  · set kap := IntermediateField.adjoin C (B \ {x})
    set L' := IntermediateField.adjoin kap ({x} : Set K)
    haveI : Algebra.IsAlgebraic (IntermediateField.adjoin C B) K := by
      have := hB.isAlgebraic_field
      rwa [Subtype.range_coe] at this
    have hle : ∀ y ∈ IntermediateField.adjoin C B, y ∈ L' := by
      intro y hy
      have : y ∈ L'.restrictScalars C := by
        rw [IntermediateField.adjoin_adjoin_left]
        exact IntermediateField.adjoin.mono C _ _ (Set.subset_sdiff_union _ _) hy
      exact this
    haveI := alg_transfer (IntermediateField.adjoin C B) L' hle
    exact fin_of_alg (fg_tower (L := L') (fg_tower (L := kap) hfg)) inferInstance

theorem setting_of (h1a : S1a) {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ (kap : IntermediateField C K) (_ : CharZero kap) (dd : Derivation kap K K),
      (∀ y ∈ A, y ≠ x → dd y = 0) ∧ dd x = 1 ∧ IsogenyEstimate.M.Setting x dd x := by
  obtain ⟨kap, hsub, htr, hfin, hfg'⟩ := basis_kap hfg A hA x hx
  haveI hcz : CharZero kap :=
    ⟨fun a b hab => Nat.cast_injective (R := K) (by simpa using congrArg Subtype.val hab)⟩
  obtain ⟨dd, hdd⟩ := h1a kap K hfg' x htr
  refine ⟨kap, hcz, dd, fun y hy hyx => ?_, hdd, htr, hfin, by rw [hdd]; exact one_ne_zero, h0, h1⟩
  have hyk : y ∈ kap := hsub ⟨hy, hyx⟩
  have := dd.map_algebraMap ⟨y, hyk⟩
  simpa using this

theorem rk_pair_le_one {C K : Type} [Field C] [Field K] [Algebra C K] (a b : K)
    (h : a ≠ b → ¬ AlgebraicIndepOn C id ({a, b} : Set K)) : rk C ({a, b} : Set K) ≤ 1 := by
  by_cases hab : a = b
  · subst hab
    rw [Set.pair_eq_singleton]
    exact (Matroid.eRk_le_encard _ _).trans (by simp)
  · have hfin : ({a, b} : Set K).Finite := Set.toFinite _
    have hni : ¬ (AlgebraicIndependent.matroid C K).Indep {a, b} := h hab
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite hfin, Set.encard_pair hab] at hni
    have hle : rk C ({a, b} : Set K) ≤ 2 :=
      (Matroid.eRk_le_encard _ _).trans_eq (Set.encard_pair hab)
    have hlt : rk C ({a, b} : Set K) < 2 := lt_of_le_of_ne hle hni
    rwa [← one_add_one_eq_two, ENat.lt_add_one_iff ENat.one_ne_top] at hlt

end S7field

end LieBracketDerivationAlgebra

end ZilberPinkModular.S

namespace ZilberPinkModular.S

namespace LieBracketDerivationAlgebra

section S7end

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem schwarzianVectorFieldMatrix_mulVec_apply_zero (t s r : K) (y : Fin 3 → K) :
    (SchwarzianVectorFieldMatrix t s r *ᵥ y) 0 = (y 0 + t * y 1 + t ^ 2 * y 2) / s := by
  simp [SchwarzianVectorFieldMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem schwarzianTransitionMatrix_apply_zero_two (h3c : S3c) (h3d : S3d) {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C))
    (t s r : ι → K) (i k : ι) (hsi : s i ≠ 0) :
    schwarzianTransitionMatrix θ t s r i k 0 2 =
      (s i)⁻¹ * (SchwarzianVectorFieldMatrix (t k) (s k) (r k) *ᵥ (thK θ *ᵥ ![t i ^ 2, -2 * t i, 1])) 0 := by
  have hdet : IsUnit (SchwarzianVectorFieldMatrix (t i) (s i) (r i)).det := by
    rw [h3c K (t i) (s i) (r i) hsi]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hNM := Matrix.nonsing_inv_mul _ hdet
  have hw := h3d K (t i) (s i) (r i) hsi
  have hN : (SchwarzianVectorFieldMatrix (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, 1] = (s i)⁻¹ • ![t i ^ 2, -2 * t i, 1] := by
    have h1 : (SchwarzianVectorFieldMatrix (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, s i] = ![t i ^ 2, -2 * t i, 1] := by
      rw [← hw]
      unfold schwarzianMulVec
      rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    have e3 : (![0, 0, 1] : Fin 3 → K) = (s i)⁻¹ • ![0, 0, s i] := by
      funext j; fin_cases j <;> simp [hsi]
    rw [e3, Matrix.mulVec_smul, h1]
  have hcol : schwarzianTransitionMatrix θ t s r i k 0 2 = (schwarzianTransitionMatrix θ t s r i k *ᵥ ![0, 0, 1]) 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hcol, schwarzianTransitionMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem e0_ne : (Pi.single 0 (1 : C) : Fin 3 → C) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

theorem toMatrix_col_zero_eq_apply_single (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (j : Fin 3) :
    LinearMap.toMatrix' θ.toLinearMap j 0 = θ (Pi.single 0 (1 : C) : Fin 3 → C) j := by
  rw [LinearMap.toMatrix'_apply]
  rfl

theorem t_absurd (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (ti tk : K) (htk : Transcendental C tk)
    (hne : ti ≠ tk)
    (hrel : (thK θ *ᵥ ![ti ^ 2, -2 * ti, 1]) 0 + tk * (thK θ *ᵥ ![ti ^ 2, -2 * ti, 1]) 1 +
      tk ^ 2 * (thK θ *ᵥ ![ti ^ 2, -2 * ti, 1]) 2 = 0) :
    ¬ AlgebraicIndepOn C id ({ti, tk} : Set K) := by
  intro hind
  have hnot : ti ∉ ({tk} : Set K) := hne
  obtain ⟨_, htr⟩ := (AlgebraicIndepOn.insert_iff hnot).mp hind
  rw [Set.image_id] at htr
  let φ : Fin 3 → K := fun a => thK θ 0 a + tk * thK θ 1 a + tk ^ 2 * thK θ 2 a
  have hmem : ∀ (j a : Fin 3), thK (K := K) θ j a ∈ Algebra.adjoin C ({tk} : Set K) :=
    fun j a => Subalgebra.algebraMap_mem _ _
  have htkm : tk ∈ Algebra.adjoin C ({tk} : Set K) := Algebra.subset_adjoin rfl
  have hφmem : ∀ a, φ a ∈ Algebra.adjoin C ({tk} : Set K) := fun a =>
    add_mem (add_mem (hmem 0 a) (mul_mem htkm (hmem 1 a))) (mul_mem (pow_mem htkm 2) (hmem 2 a))
  have hrel' : φ 0 * ti ^ 2 + (-2 * φ 1) * ti + φ 2 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hrel
    simp only [φ]
    linear_combination hrel
  let b : Fin 3 → K := ![φ 0, -(φ 1 + φ 1), φ 2]
  have hbmem : ∀ j, b j ∈ Algebra.adjoin C ({tk} : Set K) := by
    intro j
    fin_cases j
    · exact hφmem 0
    · exact neg_mem (add_mem (hφmem 1) (hφmem 1))
    · exact hφmem 2
  let a : Fin 3 → Algebra.adjoin C ({tk} : Set K) := fun j => ⟨b j, hbmem j⟩
  let p : Polynomial (Algebra.adjoin C ({tk} : Set K)) :=
    Polynomial.C (a 0) * Polynomial.X ^ 2 + Polynomial.C (a 1) * Polynomial.X +
      Polynomial.C (a 2)
  have hp2 : p.coeff 2 = a 0 := by
    simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have ha0 : a 0 ≠ 0 := by
    intro h0
    have hφ0 : φ 0 = 0 := congrArg Subtype.val h0
    set Θ := LinearMap.toMatrix' θ.toLinearMap with hΘ
    let q : Polynomial C := Polynomial.C (Θ 0 0) + Polynomial.C (Θ 1 0) * Polynomial.X +
      Polynomial.C (Θ 2 0) * Polynomial.X ^ 2
    have hq : Polynomial.aeval tk q = φ 0 := by
      simp [q, φ, thK, hΘ]
      ring
    have hq0 : q = 0 := by
      by_contra hq0
      exact htk ⟨q, hq0, hq.trans hφ0⟩
    have c0 : Θ 0 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 0) hq0
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c1 : Θ 1 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 1) hq0
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c2 : Θ 2 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 2) hq0
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    apply e0_ne (C := C)
    apply θ.injective
    rw [map_zero]
    funext j
    fin_cases j
    · rw [← toMatrix_col_zero_eq_apply_single]; exact c0
    · rw [← toMatrix_col_zero_eq_apply_single]; exact c1
    · rw [← toMatrix_col_zero_eq_apply_single]; exact c2
  have hp0 : p ≠ 0 := fun h => ha0 (by rw [← hp2, h, Polynomial.coeff_zero])
  have heval : Polynomial.aeval ti p = 0 := by
    simp only [p, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      Subalgebra.algebraMap_eq]
    change φ 0 * ti ^ 2 + -(φ 1 + φ 1) * ti + φ 2 = 0
    linear_combination hrel'
  exact htr ⟨p, hp0, heval⟩

theorem thK_ne (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : thK (K := K) θ ≠ 0 := by
  intro h
  have e := thK_mulVec_map (K := K) θ (Pi.single 0 (1 : C) : Fin 3 → C)
  rw [h, Matrix.zero_mulVec] at e
  apply e0_ne (C := C)
  apply θ.injective
  rw [map_zero]
  funext j
  have := congrFun e j
  simp only [Pi.zero_apply] at this
  exact (algebraMap C K).injective (by rw [← this, Pi.zero_apply, map_zero])

end S7end

end LieBracketDerivationAlgebra

open LieBracketDerivationAlgebra Matrix in
theorem S7_of (h1a : S1a) (h3c : S3c) (h3d : S3d) (h3e : S3e) : S7 := by
  intro C K _ _ _ _ _ _ ι _ t l s r Ds hs hU i k _ θ hθ hθk
  classical
  have hder := psi_der h3c h3e hs hU i k θ hθ hθk
  have hli_ind : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.l_tr i)
  constructor
  · apply rk_pair_le_one
    intro htne hind
    obtain ⟨kap, _, dd, _, _, hset⟩ :=
      setting_of h1a hs.fg {l i} hli_ind (l i) rfl (hs.l_ne_zero i) (hs.l_ne_one i)
    have hM2 := IsogenyEstimate.M.M2_holds kap K (l i) dd (l i) (l k) hset (hs.l_ne_zero k) (hs.l_ne_one k)
      (schwarzianTransitionMatrix θ t s r i k) (hder (dd.restrictScalars C))
    rw [schwarzianTransitionMatrix_apply_zero_two h3c h3d θ t s r i k (hs.s_ne i), schwarzianVectorFieldMatrix_mulVec_apply_zero] at hM2
    have hrel := (mul_eq_zero.mp hM2).resolve_left (inv_ne_zero (hs.s_ne i))
    have hrel' := (div_eq_zero_iff.mp hrel).resolve_right (hs.s_ne k)
    exact t_absurd θ (t i) (t k) (hs.t_tr k) htne hrel' hind
  · apply rk_pair_le_one
    intro hlne hind
    obtain ⟨kap, _, dd, hkill, hdd1, hset⟩ :=
      setting_of h1a hs.fg {l i, l k} hind (l k) (by simp) (hs.l_ne_zero k) (hs.l_ne_one k)
    have hli : dd (l i) = 0 := hkill (l i) (by simp) hlne
    have hE := hder (dd.restrictScalars C)
    simp only [Derivation.restrictScalars_apply, hli, hdd1, zero_smul, sub_zero, one_smul,
      Derivation.coe_restrictScalars] at hE
    have hMk : IsUnit (SchwarzianVectorFieldMatrix (t k) (s k) (r k)).det := by
      rw [h3c K (t k) (s k) (r k) (hs.s_ne k)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    have hMi : IsUnit (SchwarzianVectorFieldMatrix (t i) (s i) (r i)).det := by
      rw [h3c K (t i) (s i) (r i) (hs.s_ne i)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    obtain ⟨c, hc⟩ : ∃ c, (fun a => schwarzianTransitionMatrix θ t s r i k a c) ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hΨ0 : schwarzianTransitionMatrix θ t s r i k = 0 := by
        ext a c
        exact congrFun (hall c) a
      apply thK_ne (K := K) θ
      have e : (SchwarzianVectorFieldMatrix (t k) (s k) (r k))⁻¹ * schwarzianTransitionMatrix θ t s r i k * SchwarzianVectorFieldMatrix (t i) (s i) (r i) =
          thK θ := by
        rw [schwarzianTransitionMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMk,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMi, Matrix.mul_one]
      rw [← e, hΨ0, Matrix.mul_zero, Matrix.zero_mul]
    apply IsogenyEstimate.M.M3_holds kap K (l k) dd (l k) hset _ hc
    apply Matrix.det_eq_zero_of_column_eq_zero 1
    intro a
    have e := congrFun (congrFun hE a) c
    simp only [Matrix.map_apply] at e
    show dd (schwarzianTransitionMatrix θ t s r i k a c) -
      dd (l k) * (IsogenyEstimate.M.BracketMatrixAtPoint (l k) *ᵥ fun a => schwarzianTransitionMatrix θ t s r i k a c) a = 0
    rw [e, hdd1, one_mul, Matrix.mul_apply]
    simp [Matrix.mulVec, dotProduct]

end ZilberPinkModular.S

namespace ZilberPinkModular.S

namespace LieBracketDerivationAlgebra

section S5

open Matrix

theorem bracket_self_eq_zero₂ {R : Type} [CommRing R] (p : Fin 3 → R) : br p p = 0 := by
  funext j; fin_cases j <;> simp [br] <;> ring

theorem bracket_linear_combination_eq_det_smul {R : Type} [CommRing R] (a b c d : R) (x y : Fin 3 → R) :
    br (a • x + b • y) (c • x + d • y) = (a * d - b * c) • br x y := by
  funext j; fin_cases j <;> simp [br] <;> ring

theorem bracket_smul_left_commRing {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : br (c • p) q = c • br p q := by
  funext j; fin_cases j <;> simp [br] <;> ring

theorem bracket_smul_right_commRing {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : br p (c • q) = c • br p q := by
  funext j; fin_cases j <;> simp [br] <;> ring

theorem normal_line {C : Type} [Field C] (P : Submodule C (Fin 3 → C)) (hP : P ≠ ⊤)
    (hbr : ∀ p ∈ P, ∀ p' ∈ P, br p p' ∈ P) :
    ∃ q : Fin 3 → C, q ≠ 0 ∧ ∀ p ∈ P, ∃ c : C, br p q = c • q := by
  classical
  by_cases hab : ∀ p ∈ P, ∀ p' ∈ P, br p p' = 0
  · by_cases h0 : P = ⊥
    · refine ⟨Pi.single 0 1, fun h => by simpa using congrFun h 0, fun p hp => ⟨0, ?_⟩⟩
      rw [h0, Submodule.mem_bot] at hp
      subst hp
      funext j; fin_cases j <;> simp [br]
    · obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      exact ⟨q, hq0, fun p hp => ⟨0, by rw [hab p hp q hq, zero_smul]⟩⟩
  · push_neg at hab
    obtain ⟨p1, hp1, p2, hp2, hq⟩ := hab
    have hli : LinearIndependent C ![p1, p2] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab0
      by_contra hne
      apply hq
      rcases not_and_or.mp hne with ha | hb
      · have e : p1 = (-(b / a)) • p2 := by
          have : a • p1 = -(b • p2) := eq_neg_of_add_eq_zero_left hab0
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ ha, one_smul]
        rw [e, bracket_smul_left_commRing, bracket_self_eq_zero₂, smul_zero]
      · have e : p2 = (-(a / b)) • p1 := by
          have : b • p2 = -(a • p1) := eq_neg_of_add_eq_zero_right hab0
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ hb, one_smul]
        rw [e, bracket_smul_right_commRing, bracket_self_eq_zero₂, smul_zero]
    have hle : Submodule.span C (Set.range ![p1, p2]) ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact hp1
      · exact hp2
    have hfr : Module.finrank C (Submodule.span C (Set.range ![p1, p2])) = 2 := by
      rw [finrank_span_eq_card hli]; simp
    have hlt : Module.finrank C P < 3 := by
      have := Submodule.finrank_lt hP
      simpa using this
    have heq : Submodule.span C (Set.range ![p1, p2]) = P :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hmem : ∀ p ∈ P, ∃ a b : C, p = a • p1 + b • p2 := by
      intro p hp
      rw [← heq, Submodule.mem_span_range_iff_exists_fun] at hp
      obtain ⟨c, hc⟩ := hp
      refine ⟨c 0, c 1, ?_⟩
      rw [← hc, Fin.sum_univ_two]
      rfl
    obtain ⟨c, d, hcd⟩ := hmem _ (hbr p1 hp1 p2 hp2)
    refine ⟨br p1 p2, hq, fun p hp => ?_⟩
    obtain ⟨a, b, hab⟩ := hmem p hp
    refine ⟨a * d - b * c, ?_⟩
    conv_lhs => rw [hab, hcd]
    rw [bracket_linear_combination_eq_det_smul]

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem der_mulVec_const (δ : Derivation C K K) (M : Matrix (Fin 3) (Fin 3) K) (q : Fin 3 → C) :
    (fun a => δ ((M *ᵥ fun j => algebraMap C K (q j)) a)) =
      M.map δ *ᵥ fun j => algebraMap C K (q j) := by
  funext a
  simp [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, mul_comm]

end S5

end LieBracketDerivationAlgebra

open LieBracketDerivationAlgebra Matrix in
theorem S5_of (h1a : S1a) (h3c : S3c) (h3e : S3e) (h4c : S4c) : S5 := by
  intro C K _ _ _ _ _ _ ι _ t l s r Ds hs hU i q
  classical
  by_contra hno
  push_neg at hno
  set P := (hC C t l s r).map (LinearMap.proj i)
  have hP : P ≠ ⊤ := by
    intro htop
    have : q ∈ P := by rw [htop]; trivial
    obtain ⟨h, hh, hhi⟩ := Submodule.mem_map.mp this
    exact hno h hh hhi
  have hbrP : ∀ p ∈ P, ∀ p' ∈ P, br p p' ∈ P := by
    intro p hp p' hp'
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hp
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hp'
    exact Submodule.mem_map.mpr ⟨brT u v, h4c C K ι t l s r Ds hs u hu v hv, rfl⟩
  obtain ⟨q0, hq0, hnorm⟩ := normal_line P hP hbrP
  set Q : Fin 3 → K := fun j => algebraMap C K (q0 j) with hQ
  have hext : ∀ v ∈ DerivationFormSpan C t l s r, ∃ c : K, br (v i) Q = c • Q := by
    intro v hv
    rw [hU] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hnorm (u i) (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
      refine ⟨algebraMap C K c, ?_⟩
      show br (fun j => algebraMap C K (u i j)) Q = _
      rw [hQ, bracket_algebraMap, hc]
      funext j
      simp
    | zero => exact ⟨0, by rw [Pi.zero_apply, bracket_zero_left₂, zero_smul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c1, h1⟩ := hx
      obtain ⟨c2, h2⟩ := hy
      exact ⟨c1 + c2, by rw [Pi.add_apply, bracket_add_left, h1, h2, add_smul]⟩
    | smul a x _ hx =>
      obtain ⟨c1, h1⟩ := hx
      exact ⟨a * c1, by rw [Pi.smul_apply, bracket_smul_left, h1, smul_smul]⟩
  have hli_ind : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.l_tr i)
  obtain ⟨kap, _, dd, _, hdd1, hset⟩ :=
    setting_of h1a hs.fg {l i} hli_ind (l i) rfl (hs.l_ne_zero i) (hs.l_ne_one i)
  set δ := dd.restrictScalars C
  obtain ⟨c, hc⟩ := hext (omegaT t l s r δ) (Submodule.subset_span ⟨δ, rfl⟩)
  set M := SchwarzianVectorFieldMatrix (t i) (s i) (r i)
  set n := M *ᵥ Q
  have hdet : IsUnit M.det := by
    rw [h3c K (t i) (s i) (r i) (hs.s_ne i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hn0 : n ≠ 0 := by
    intro h0
    apply hq0
    have : Q = 0 := by
      rw [← Matrix.one_mulVec Q, ← Matrix.nonsing_inv_mul _ hdet, ← Matrix.mulVec_mulVec]
      show M⁻¹ *ᵥ n = 0
      rw [h0, Matrix.mulVec_zero]
    funext j
    exact (algebraMap C K).injective (by rw [Pi.zero_apply, map_zero]; exact congrFun this j)
  have hdn : (fun a => dd (n a)) = IsogenyEstimate.M.BracketMatrixAtPoint (l i) *ᵥ n + c • n := by
    have e1 := der_mulVec_const δ M q0
    have e2 := h3e C K (t i) (l i) (s i) (r i) δ (hs.s_ne i) (hs.l_ne_zero i) (hs.l_ne_one i)
    have hδl : δ (l i) = 1 := hdd1
    change (fun a => δ (n a)) = _
    rw [e1, e2, hδl, one_smul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      adMat_mulVec]
    have hω : omegaT t l s r δ i = omega (t i) (l i) (s i) (r i) δ := rfl
    rw [← hω, hc, Matrix.mulVec_smul]
  have hcol : ∀ a, IsogenyEstimate.M.nablaWronskian dd (l i) n a 1 = c * IsogenyEstimate.M.nablaWronskian dd (l i) n a 0 := by
    intro a
    show dd (n a) - dd (l i) * (IsogenyEstimate.M.BracketMatrixAtPoint (l i) *ᵥ n) a = c * n a
    rw [congrFun hdn a, hdd1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  apply IsogenyEstimate.M.M3_holds kap K (l i) dd (l i) hset n hn0
  rw [Matrix.det_fin_three, hcol 0, hcol 1, hcol 2]
  ring

end ZilberPinkModular.S
