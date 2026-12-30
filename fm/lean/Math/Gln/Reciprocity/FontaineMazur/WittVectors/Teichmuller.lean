import Gln.Reciprocity.FontaineMazur.WittVectors.Curves

noncomputable section

open NumberField Function Discrete CatZeroCone EuclideanCone ModP DigitProfile Filter Topology
  Module LatticeBox FiltrationCone LocalFrame ResiduePoint ParabolicBundle LimitBundleFiltration
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Witt

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

variable (P : ResiduePoint (𝓞 F)) (ν : ℝ≥0) (L : ℕ)

def win (p : ℕ) (ν : ℝ≥0) (j : ℕ) : DigitProfile := window 1 (p ^ j * ν) (p * (p ^ j * ν))

variable (A) {L} in
abbrev stack (p : ℕ) (ν : ℝ≥0) (X : SampleSpace → Fin L → 𝓞 F) : A :=
  A.digitPoint (fun j : Fin L => win p ν j) X

variable (A) {L} in
abbrev Full (p : ℕ) (ν : ℝ≥0) (X : SampleSpace → Fin L → 𝓞 F) : Prop :=
  A.HasFullNorm (fun j : Fin L => win p ν j) X

variable (F) in
def diag (V : SampleSpace → ℤ) : SampleSpace → Fin L → 𝓞 F := fun o _ => V o

def teich (p L : ℕ) (s : 𝓞 F) : Fin L → 𝓞 F := fun j => s ^ p ^ (L - 1 - j)

def wins (p : ℕ) (ν : ℝ≥0) (L : ℕ) : DigitProfile := ∑ j : Fin L, win p ν j

variable (F) in
def integerSplittingHoms : SplittingHoms F ℤ Unit where
  hom := Int.castRingHom _
  surjective v n z := by
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective (z ())
    exact ⟨x, funext fun _ => by simpa using hx⟩

abbrev one : Basis Unit ℤ ℤ := .singleton Unit ℤ

variable (A) in
abbrev frame : LocalFrame A ℤ Unit Unit := ⟨integerSplittingHoms F, P, one⟩

variable (A) in
abbrev frame₂ : LocalFrame A (ℤ × ℤ) (Unit ⊕ Unit) (Unit ⊕ Unit) := ⟨(integerSplittingHoms F).prod, P, one.prod one⟩

abbrev frob (κ : Type) : Frobenius κ P.p := ⟨1, P.prime.out.one_lt⟩

@[simp] theorem hom_inl (x : ℤ × ℤ) (k) : (integerSplittingHoms F).prod.hom x (.inl k) = x.1 := rfl
@[simp] theorem hom_inr (x : ℤ × ℤ) (k) : (integerSplittingHoms F).prod.hom x (.inr k) = x.2 := rfl

theorem isFrobenius₂ : (frame₂ A P).IsFrobenius (frob P _) where
  exists_injOn k₀ := by
    refine ⟨(1, 0), ?_, fun k => by cases k <;> cases k₀ <;> simp⟩
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩
    cases k <;> cases k' <;> simp
  residueMap_apply k x := by cases k <;> simp [LocalFrame.residueMap, ← frobenius_def]

variable {ν} (hν : 0 < ν)

def periodic (γ : Profile) : DigitProfile :=
  (frob P Unit).weightedDigits (NNReal.coe_pos.2 hν) (.range L) (fun _ => γ) ()

theorem periodDigits_range (κ) : (frob P κ).periodDigits (NNReal.coe_pos.2 hν) (.range L) = wins P.p ν L := by
  refine DigitProfile.ext fun i => Profile.ext fun μ => ?_
  have mem (j) := (frob P κ).mem_period_iff (t := ν) (μ := μ) (i := j) hν
  rw [Frobenius.periodDigits_apply, wins, DigitProfile.sum_apply,
    ← Finset.sum_range fun j => win P.p ν j i μ, Multiset.count_eq_of_nodup (Multiset.nodup_range L)]
  simp only [win, window_apply, mem]
  by_cases hi : i = 0 <;> by_cases hμ : ν < μ <;> by_cases h : periodIndex P.p ν μ < L <;>
    simp [hi, hμ, h]

theorem periodic_one : periodic P L hν 1 = wins P.p ν L :=
  (congrFun ((frob P Unit).weightedDigits_one (NNReal.coe_pos.2 hν)) ()).trans (periodDigits_range P L hν _)

variable (A) in
theorem central (γ k) :
    (frame₂ A P).IsCentral (P.p ^ L) (wins P.p ν L) (Pi.single k (periodic P L hν γ)) := by
  have h := (isFrobenius₂ (A := A) P).isCentral_weightedDigits (NNReal.coe_pos.2 hν) (.range L) (Pi.single k γ)
  rw [periodDigits_range P L hν, Multiset.card_range] at h
  convert h using 1
  refine funext fun k' => DigitProfile.ext fun i => Profile.ext fun μ => ?_
  by_cases eq : k' = k <;>
    simp [eq, periodic, Frobenius.weightedDigits_apply, Frobenius.periodDigits_apply, Pi.single_apply]

include hν

theorem isWindowSum : IsWindowSum P.p (P.p ^ L) (wins P.p ν L) := by
  have h := IsWindowSum.mk P.prime.out
    ((frob P Unit).isIndicatorSum_periodCount (t := ν) (M := .range L) hν)
  rw [← periodDigits_range P L hν Unit]
  conv in P.p ^ L => rw [← Multiset.card_range L]
  exact h

theorem isCompactlySupported_win (j) : (win P.p ν j).IsCompactlySupported :=
  isCompactlySupported_window _ (mul_pos ((frob P Unit).pow_pos j) hν) _

variable {L}

omit hν in
theorem win_le_wins (p) (j : Fin L) : win p ν j ≤ wins p ν L :=
  Finset.single_le_sum (f := fun j : Fin L => win p ν j) (fun _ _ => zero_le) (Finset.mem_univ j)

theorem inner_wins (j : Fin L) : logInner (win P.p ν j) (wins P.p ν L) = logMass (win P.p ν j) :=
  logInner_eq_logMass_of_eq_one_on_support fun i μ ne =>
    ((isWindowSum P L hν).isIndicator () i μ).resolve_left fun zero =>
      ne (le_zero_iff.1 (zero ▸ le_def.1 (win_le_wins P.p j) i μ))

omit hν in
theorem logInner_win_self (p j) : logInner (win p ν j) (win p ν j) = logMass (win p ν j) :=
  logInner_eq_logMass_of_eq_one_on_support fun i μ => (isIndicator_window () i μ).resolve_left

theorem logMass_win (j) : logMass (win P.p ν j) = Real.log P.p := by
  have pos : (0 : ℝ) < P.p ^ j * ν := mul_pos ((frob P Unit).pow_pos j) hν
  rw [win, logMass_window pos (le_mul_of_one_le_left pos.le (frob P Unit).one_lt_cast.le),
    mul_div_cancel_right₀ _ pos.ne', Nat.cast_one, one_mul]

theorem inner_stack :
    profileInner (fun j : Fin L => win P.p ν j) (fun j => win P.p ν j) = L * Real.log P.p := by
  simp [profileInner, logInner_win_self, logMass_win P hν]

variable {P} {V V' : SampleSpace → ℤ} {β : Type} {Z : SampleSpace → β}

variable (A) in
theorem stack_diag (hV : UniformMod one (P.p ^ L) V Z) : Full A P.p ν (diag F L V) ∧
    stack A P.p ν (diag F L V) = pt A (wins P.p ν L) (V ·) := by
  have sum := isWindowSum P L hν
  have h : A.HasFullNorm (fun _ : Unit => wins P.p ν L) fun o _ => V o :=
    sum.hasFullNorm_hom (C := integerSplittingHoms F) hV
  have loc : IsLocal (diag F L V) := hV.isLocal.comp fun n _ => (n : 𝓞 F)
  have compact (j : Fin L) := isCompactlySupported_win P hν j
  have split : (fun _ : Unit => wins P.p ν L) = ∑ j : Fin L, fun _ : Unit => win P.p ν j := by
    funext; simp [wins]
  have norm : ‖pt A (wins P.p ν L) (V ·)‖ ^ 2 = L * Real.log P.p := by
    rw [h.norm_sq_eq, sum.isIndicator.profileInner_self]
    simp [profileMass, sum.logMass_eq]
  have short : ‖stack A P.p ν (diag F L V)‖ ^ 2 ≤ L * Real.log P.p :=
    A.norm_digitPoint_sq_le.trans (inner_stack P hν ▸ A.norm_limitDigitFiltration_sq_le compact)
  have sees : L * Real.log P.p ≤ ⟪stack A P.p ν (diag F L V), pt A (wins P.p ν L) (V ·)⟫ := by
    have h' := h
    rw [split] at h'
    rw [pt, split, h'.digitPoint_sum, ← inner_stack P hν]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_inner_le_inner_coneSum ..)
    simpa [profileInner] using profileInner_le_inner_digitPoint (a := fun _ : Unit => win P.p ν j)
      (V := fun o _ => (V o : 𝓞 F)) compact loc (fun _ => j) rfl rfl
      (h.of_le fun _ => win_le_wins P.p j).norm_sq_eq.ge
  have eq : stack A P.p ν (diag F L V) = pt A (wins P.p ν L) (V ·) :=
    eq_of_norm_sq_add_norm_sq_le_two_mul_inner (by linarith)
  exact ⟨(hasFullNorm_and_reduce_eq compact loc (by rw [inner_stack P hν, ← norm, ← eq])).1, eq⟩

variable (joint : UniformMod (one.prod one) (P.p ^ L) (pair V V'))
include joint

omit hν in
theorem point_inl (b) : (frame₂ A P).digitPoint A (Pi.single (.inl ()) b) (pair V V') = pt A b (V ·) :=
  pt_single (joint.isLocal.comp _) _

omit hν in
theorem point_inr (b) : (frame₂ A P).digitPoint A (Pi.single (.inr ()) b) (pair V V') = pt A b (V' ·) :=
  pt_single (joint.isLocal.comp _) _

theorem apart (γ) :
    ⟪P.red (stack A P.p ν (diag F L V)), P.red (pt A (periodic P L hν γ) (V' ·))⟫ ≤ 0 := by
  have h := central A P L hν 1 (.inl ())
  have h' := central A P L hν γ (.inr ())
  have kept := h'.preservesInner joint h.eqOneOnSupport
  rwa [PreservesInner, HasWindowModulus.inner_digitPoint_eq_profileInner
    ⟨_, h.isWindowSum, h.eqOneOnSupport.add h'.eqOneOnSupport⟩ joint, inner_single (by simp),
    point_inl joint, point_inr joint, periodic_one, ← (stack_diag A hν joint.fst).2] at kept

theorem apart_stacks : ⟪P.red (stack A P.p ν (diag F L V)), P.red (stack A P.p ν (diag F L V'))⟫ ≤ 0 := by
  simpa only [periodic_one, ← (stack_diag A hν joint.snd).2] using apart (A := A) hν joint 1

variable (A) in
theorem full_form (b : Fin L → 𝓞 F) : Full A P.p ν (diag F L V + b • diag F L V') :=
  (translate (stack_diag A hν joint.fst).1 (stack_diag A hν joint.snd).1 b
    ((P.inner_le_inner_red ..).trans (apart_stacks hν joint))).1

variable (A) in
theorem full_pair : A.HasFullNorm (fun _ => wins P.p ν L) (pairVec (V ·) (V' ·)) :=
  (isWindowSum P L hν).hasFullNorm_hom (C := (integerSplittingHoms F).prod) joint

theorem cap (γ) {w : A.LimitFibre P} (sees : ∀ {o c},
    (∀ b : Fin L → 𝓞 F, c ≤ ⟪stack A P.p ν (diag F L V + b • diag F L V'), o⟫) → c ≤ ⟪w, P.red o⟫) :
    ⟪w, P.red (pt A (periodic P L hν γ) (V ·)) ∔ P.red (pt A (periodic P L hν γ) (V' ·))⟫ ≤
      ∑ j : Fin L, logInner (win P.p ν j) (periodic P L hν γ) := by
  have h := central A P L hν γ (.inl ())
  have h' := central A P L hν γ (.inr ())
  have both := h.add h'
  rw [← point_inl joint, ← point_inr joint, ← (h'.preservesInner joint h.eqOneOnSupport).red_coneAdd,
    ← HasWindowModulus.digitPoint_add ⟨_, h.isWindowSum, both.eqOneOnSupport⟩ joint]
  set Γ := periodic P L hν γ
  have eq : Pi.single (.inl ()) Γ + Pi.single (.inr ()) Γ = fun _ : Unit ⊕ Unit => Γ :=
    funext fun k => by cases k <;> simp
  rw [eq] at both ⊢
  obtain ⟨v, s, sum, kept⟩ := both.exists_add
  have covers : HasWindowModulus P.p (P.p ^ L) ((fun _ => Γ) + v) :=
    sum ▸ h.isWindowSum.hasWindowModulus.smul s
  have each (k) : Γ + v k = s • wins P.p ν L := congrFun sum k
  obtain ⟨o, ho⟩ := joint.uniform.exists_isOppositeInfo A
  have total := inner_add_inner_le w (P.red ((frame₂ A P).digitPoint A (fun _ => Γ) (pair V V')))
    (P.red ((frame₂ A P).digitPoint A v (pair V V')))
  rw [← (kept joint).red_coneAdd, ← covers.digitPoint_add joint, sum, SplittingHoms.digitPoint_smul,
    P.red_smul, EuclideanCone.inner_smul_right] at total
  have opposite := (P.isOpposite_red ho).inner_add_inner_nonpos w
  rw [← show P.red _ = P.red _ from h.isWindowSum.reducedDigitPoint_digitPoint (Φ := frame₂ A P) joint]
    at opposite
  have low := sees fun b => A.neg_profileMass_le_inner_digitPoint_of_isOppositeInfo
    (fun j : Fin L => isCompactlySupported_win P hν j) (full_form A hν joint b).isLocal ho
  have rest : ∑ j : Fin L, logInner (win P.p ν j) (v (.inl ())) ≤
      ⟪w, P.red ((frame₂ A P).digitPoint A v (pair V V'))⟫ := sees fun b => by
    have full := full_form A hν joint b
    rw [← A.isConeEmbedding_reduce.map_inner, full.reduce_digitPoint]
    refine full.profileInner_le_inner (b := fun _ => v (.inl ())) ?_
      fun _ => covers.right.isCompactlySupported _
    exact ((covers.right.hasFullNorm_hom (C := (integerSplittingHoms F).prod) joint).absorbsTranslation.comp
      (d := fun _ : Fin L => v (.inl ())) (Matrix.toLin' (Matrix.of fun j => Sum.elim 1 fun _ => b j))
      fun _ k _ => (add_left_cancel ((each _).trans (each k).symm)).le).congr fun _ _ o => by
        simp [Matrix.mulVec, dotProduct, diag, pair]
  have adds : ∑ j : Fin L, logInner (win P.p ν j) Γ + ∑ j : Fin L, logInner (win P.p ν j) (v (.inl ())) =
      s * profileMass fun j : Fin L => win P.p ν j := by
    refine (profileInner_add_right (b := fun _ => Γ) (v := fun _ => v (.inl ()))
      fun j : Fin L => isCompactlySupported_win P hν j).symm.trans ?_
    simp [profileInner, profileMass, each, logInner_smul_right, inner_wins P hν, Finset.mul_sum]
  nlinarith [s.coe_nonneg]

theorem teichmuller {δ : ℝ≥0} (hδ : δ ≠ 0) {s : 𝓞 F}
    (deep : s ≠ 0 → (δ : ℝ) ≤ P.p ^ (L - 1) * ν * P.ideal.ord (s : F)) :
    (P.scaledPairing A hδ).SamePairing (stack A P.p ν (diag F L V + teich P.p L s • diag F L V'))
      (stack A P.p ν (diag F L V)) := by
  have pos := (frob P Unit).pow_pos
  have ge := (frob P Unit).one_lt_cast.le
  let e (j : Fin L) := P.p ^ (L - 1 - j)
  have powers (j : Fin L) : (P.p : ℝ) ^ (L - 1) = e j * P.p ^ (j : ℕ) := by
    rw [Nat.cast_pow, ← pow_add]; congr 1; omega
  choose Ω degree fibres contacts using fun j : Fin L => exists_power (mul_pos (pos j) hν)
    ((full_pair A hν joint).of_le fun _ => win_le_wins P.p j) (e j)
  let X (u : OnePoint (𝓞 F)) (o) (j : Fin L) := top (V ·) (V' ·) (u.map (· ^ e j)) o
  have X_eq (u : 𝓞 F) : X u = diag F L V + teich P.p L u • diag F L V' := rfl
  have X_zero : X (0 : 𝓞 F) = diag F L V := by
    funext o j; simp [X, top, diag, e, P.prime.out.ne_zero]
  have X_one : X (1 : 𝓞 F) = diag F L (V + V') := by funext o j; simp [X, top, diag]
  have full (u) : Full A P.p ν (X u) := by
    cases u
    · exact (stack_diag A hν joint.snd).1
    · exact full_form A hν joint (teich P.p L _)
  let ρ := √(profileInner (fun j : Fin L => win P.p ν j) fun j => win P.p ν j)
  have short (u) : ‖stack A P.p ν (X u)‖ ≤ ρ := A.norm_digitPoint_le (full u).isCompactlySupported
  have mem {j i μ} (ne : win P.p ν j i μ ≠ 0) := isSupportedIn_window _ _ _ ne
  have own (u : OnePoint (𝓞 F)) (t : ℝ≥0) (c : Fin L → ℕ) (hc : ∀ j, c j = 1 ∨ c j = e j ∧ (u = (0 : 𝓞 F) ∨ u = .infty))
      (le : ∀ j, (t : ℝ) ≤ c j * (P.p ^ (j : ℕ) * ν)) :
      t * ρ ^ 2 ≤ ∑ j, con u (t • stack A P.p ν (X u)) (Ω j) := by
    rw [Real.sq_sqrt (profileInner_nonneg ..), ← profileInner_smul_right]
    refine Finset.sum_le_sum fun j _ => contacts j u _ _ _ (hc j) ((isCompactlySupported_win P hν j).smul t)
      (absorbs_smul (absorbs_entry (full u).absorbsTranslation j) t) fun i μ ne => ?_
    have val : win P.p ν j i μ = 1 := (isIndicator_window () i μ).resolve_left ne
    simpa [val] using (le j).trans (mul_le_mul_of_nonneg_left (mem ne).2.1.le (c j).cast_nonneg)
  have small (u) := own u ν 1 (fun _ => .inl rfl) fun j => by
    simpa using le_mul_of_one_le_left ν.coe_nonneg (one_le_pow₀ ge)
  obtain ⟨ξ, norm, sees, meets⟩ := exists_sum degree short
    (fun u => (eq_sum_entries (full u)).trans (coneSum_congr fun j _ => (fibres j u).symm)) hν small
  let γ : Profile := (P.p : ℝ≥0) ^ (L - 1) • .ramp (P.p * ν)
  let Γ := periodic P L hν γ
  have value (j : Fin L) (i μ) (ne : win P.p ν j i μ ≠ 0) : (Γ i μ : ℝ) = e j * μ := by
    obtain ⟨first, lo, hi⟩ := mem ne
    have ramp : (Profile.ramp (P.p * ν) (μ / P.p ^ (j : ℕ)) : ℝ) = μ / P.p ^ (j : ℕ) := by
      have nonneg : 0 ≤ μ / P.p ^ (j : ℕ) := (div_pos ((mul_pos (pos j) hν).trans lo) (pos j)).le
      show ((min (Real.toNNReal _) _ : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_min, Real.coe_toNNReal _ nonneg, min_eq_left_iff, div_le_iff₀ (pos j)]
      push_cast; linarith
    simp only [Γ, periodic]
    rw [Frobenius.weightedDigits_apply_of_mem (i := j) ⟨lo, hi⟩,
      if_pos (by rwa [Multiset.count_eq_one_of_mem (Multiset.nodup_range L) (by simp)])]
    show ((P.p : ℝ) ^ (L - 1)) * (Profile.ramp _ _ : ℝ) = _
    rw [ramp, powers j]
    field_simp [(pos j).ne']
  have weight (j : Fin L) : e j * lebesgueWeight (win P.p ν j) = logInner (win P.p ν j) Γ := by
    have ne : (e j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    rw [← logInner_eq_lebesgueWeight (b := (e j : ℝ≥0)⁻¹ • Γ) fun i μ h => by simp [value j i μ h, ne],
      logInner_smul_right]
    simp [ne]
  replace meets := meets.mono (Finset.sum_congr rfl fun j _ => weight j).le
  have covers : HasWindowModulus P.p (P.p ^ L) fun _ : Unit => Γ := ⟨_, isWindowSum P L hν,
    fun _ => by simpa using (central A P L hν γ (.inl ())).eqOneOnSupport (.inl ())⟩
  have ends (u) (hu : u = ((0 : 𝓞 F) : OnePoint (𝓞 F)) ∨ u = .infty) {U} (hU : UniformMod one (P.p ^ L) U)
      (eq : X u = diag F L U) :
      ∑ j : Fin L, logInner (win P.p ν j) Γ ≤ ∑ j, con u (pt A Γ (U ·)) (Ω j) :=
    Finset.sum_le_sum fun j _ => contacts j u _ Γ (e j) (.inr ⟨rfl, hu⟩) (covers.isCompactlySupported ())
      ((covers.hasFullNorm_hom (C := integerSplittingHoms F) hU).absorbsTranslation.congr fun _ _ o => congrFun₂ eq o j)
      fun i μ ne => (value j i μ ne).le
  obtain ⟨good, exact⟩ := good_reduction meets P norm (short (1 : 𝓞 F)) hν
    (ends _ (.inl rfl) joint.fst X_zero) (ends _ (.inr rfl) joint.snd rfl) (small _)
    (fun u => cap hν joint γ fun le => (sees fun u => le (teich P.p L u)).trans
      ((P.inner_const_le_redBundleFiltration ..).trans (inner_const_le_inner_fibre ..)))
    (X_one ▸ apart hν (by simpa [add_comm] using joint.swap.pair_add_smul 1) γ)
    (X_one ▸ apart hν (by simpa using joint.pair_add_smul 1) γ)
  rw [← X_eq, ← X_zero]
  exact schwarz_order P good hν.ne' (τ := P.p ^ (L - 1) * ν)
    (le_mul_of_one_le_left' (one_le_pow₀ (mod_cast ge))) hδ (by simpa using deep) norm (short _) (short _)
    (le_con meets exact (own _ _ e (fun _ => .inr ⟨rfl, .inl rfl⟩) fun j => by
      rw [← mul_assoc, ← powers]; simp)) (le_con meets exact (small _))

end FontaineMazurTheory.Witt
