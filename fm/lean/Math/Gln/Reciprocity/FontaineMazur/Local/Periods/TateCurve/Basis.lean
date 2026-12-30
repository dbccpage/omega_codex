import Gln.Reciprocity.FontaineMazur.ClassicalTheorems.EllipticCurves

noncomputable section

open Filter Topology Matrix PadicInt

namespace FontaineMazurTheory.Local.Periods.Tate

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ} {a b : ℤ_[ℓ]}

theorem toZModPow_eq_iff : a.toZModPow n = b.toZModPow n ↔ dist a b ≤ (ℓ : ℝ) ^ (-n : ℤ) := by
  rw [dist_eq_norm, norm_le_pow_iff_mem_span_pow, ← ker_toZModPow, RingHom.sub_mem_ker_iff]

theorem tendsto_iff {X : Type*} {l : Filter X} {f : X → ℤ_[ℓ]} :
    Tendsto f l (𝓝 a) ↔ ∀ n, ∀ᶠ x in l, (f x).toZModPow n = a.toZModPow n := by
  simp only [toZModPow_eq_iff, Metric.tendsto_nhds]
  refine ⟨fun h n => (h _ (zpow_pos (Nat.cast_pos.2 (NeZero.pos ℓ)) _)).mono fun _ => le_of_lt, fun h ε pos => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_neg_lt ℓ pos
  exact (h n).mono fun _ h => h.trans_lt hn

theorem exists_forall_residues {ι : Type} [Finite ι] {p : ℕ → (ι → ℤ_[ℓ]) → Prop}
    (congr : ∀ n v w, (∀ i, (v i).toZModPow n = (w i).toZModPow n) → p n v → p n w)
    (anti : ∀ n v, p (n + 1) v → p n v) (ne : ∀ n, ∃ v, p n v) : ∃ v, ∀ n, p n v := by
  have closed n : IsClosed {v | p n v} := isClosed_iff_frequently.2 fun w h =>
    have ⟨v, hv, e⟩ := (h.and_eventually (eventually_all.2 fun i =>
      tendsto_iff.1 ((continuous_apply i).tendsto w) n)).exists
    congr n v w e hv
  simpa using IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {v | p n v})
    anti ne (closed 0).isCompact closed

theorem val_succ_modEq (a : ℤ_[ℓ]) (n : ℕ) : (a.toZModPow (n + 1)).val ≡ (a.toZModPow n).val [MOD ℓ ^ n] := by
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_val, cast_toZModPow _ _ n.le_succ]

open Polynomial in
theorem isSquare_one_add {x : ℚ_[ℓ]} (h : ‖x‖ < 1) : IsSquare (1 + 4 * x) := by
  obtain ⟨x, rfl⟩ : ∃ y : ℤ_[ℓ], y = x := ⟨⟨x, h.le⟩, rfl⟩
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := X ^ 2 + X - C x) (a := (0 : ℤ_[ℓ])) (by simpa using h)
  obtain rfl : z ^ 2 + z = x := by simpa [sub_eq_zero] using hz
  exact ⟨2 * z + 1, by push_cast; ring⟩

theorem exists_isTateBasis {M : Type} [AddCommGroup M] (card : ∀ n, Nat.card {x : M // ℓ ^ n • x = 0} = (ℓ ^ n) ^ 2) :
    ∃ b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ M, Inputs.IsTateBasis b := by
  let T (k : ℕ) : AddSubgroup M := (nsmulAddMonoidHom k).ker
  have mem {k x} : x ∈ T k ↔ k • x = 0 := Iff.rfl
  replace card n : Nat.card (T (ℓ ^ n)) = (ℓ ^ n) ^ 2 := card n
  have card1 : Nat.card (T ℓ) = ℓ ^ 2 := by simpa using card 1
  have divisible (x : M) (h : ∃ n, ℓ ^ n • x = 0) : ∃ y, ℓ • y = x := by
    obtain ⟨n, h⟩ := h
    have : Finite (T (ℓ ^ n)) := Nat.finite_of_card_ne_zero (card n ▸ NeZero.ne _)
    have e := AddSubgroup.relIndex_mul_relIndex ⊥ (T ℓ) (T (ℓ ^ (n + 1))) bot_le fun x h => by
      rw [mem, pow_succ, mul_smul, mem.1 h, smul_zero]
    rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left, card, card1, AddSubgroup.relIndex_ker] at e
    have : (T (ℓ ^ (n + 1))).map (nsmulAddMonoidHom ℓ) = T (ℓ ^ n) := AddSubgroup.eq_of_le_of_card_ge
      (AddSubgroup.map_le_iff_le_comap.2 fun x h => (mul_smul (ℓ ^ n) ℓ x).symm.trans h)
      (mul_left_cancel₀ (NeZero.ne (ℓ ^ 2)) (by rw [e, card]; ring)).le
    exact (this.ge h).imp fun _ => And.right
  choose! r hr using divisible
  obtain ⟨β, tβ, free⟩ : ∃ β : Fin 2 → M, (∀ i, ℓ • β i = 0) ∧ ∀ a : Fin 2 → ℕ, ∑ i, a i • β i = 0 → ∀ i, ℓ ∣ a i := by
    have : Finite (T ℓ) := Nat.finite_of_card_ne_zero (card1 ▸ NeZero.ne _)
    have : Module (ZMod ℓ) (T ℓ) := AddCommGroup.zmodModule fun x => Subtype.ext x.2
    rw [Module.natCard_eq_pow_finrank (K := ZMod ℓ), Nat.card_zmod] at card1
    have β := Module.finBasisOfFinrankEq _ _ (Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le card1)
    refine ⟨(β ·), fun i => (β i).2, fun a h i => (ZMod.natCast_eq_zero_iff ..).1 ?_⟩
    exact Fintype.linearIndependent_iff.1 β.linearIndependent (a ·)
      (Subtype.ext (by simpa [Nat.cast_smul_eq_nsmul] using h)) i
  have top i n : ℓ ^ n • r^[n] (β i) = β i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', pow_succ, mul_smul, hr _ ⟨n + 1, by rw [pow_succ', mul_smul, ih, tβ]⟩, ih]
  let P i n := ℓ • r^[n] (β i)
  have tP i n : ℓ ^ n • P i n = 0 := by rw [smul_comm, top, tβ]
  have next i n : P i (n + 1) = r^[n] (β i) := by
    simp only [P, Function.iterate_succ_apply']
    exact hr _ ⟨n + 1, (mul_smul (ℓ ^ n) ..).trans (tP i n)⟩
  have down (a : Fin 2 → ℕ) n : ℓ • ∑ i, a i • P i (n + 1) = ∑ i, a i • P i n := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [next, smul_comm]
  have dvd n (a : Fin 2 → ℕ) (h : ∑ i, a i • P i n = 0) : ∀ i, ℓ ^ n ∣ a i := by
    induction n with
    | zero => simp
    | succ n ih =>
      choose c hc using ih (by rw [← down, h, smul_zero])
      simp only [hc, next, mul_nsmul, top] at h
      exact fun i => hc i ▸ mul_dvd_mul_left (ℓ ^ n) (free c h i)
  refine ⟨fun n => .mk' (fun v => ∑ i, ((v i).toZModPow n).val • P i n) fun v w => ?_, fun n v => ?_,
    fun n v => ⟨fun h i => ?_, fun h => by simp [h]⟩⟩
  · simp only [Pi.add_apply, map_add, ZMod.val_add, ← nsmul_eq_mod_nsmul _ (tP _ _), add_smul, Finset.sum_add_distrib]
  · rw [AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply, down]
    exact Finset.sum_congr rfl fun i _ => nsmul_eq_nsmul_of_modEq (val_succ_modEq ..) (tP i n)
  · exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt (dvd n (fun i => ((v i).toZModPow n).val) h i) (ZMod.val_lt _))

end FontaineMazurTheory.Local.Periods.Tate

namespace FontaineMazurTheory.Inputs.IsTateBasis

open Local.Periods.Tate

variable {ℓ : ℕ} [Fact ℓ.Prime] {M N : Type} [AddCommGroup M] [AddCommGroup N] {n : ℕ}
  {b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ M} (h : IsTateBasis b) {v w : Fin 2 → ℤ_[ℓ]}

include h

theorem eq_iff : b n v = b n w ↔ ∀ i, (v i).toZModPow n = (w i).toZModPow n := by
  rw [← sub_eq_zero, ← map_sub, h.eq_zero]
  simp only [Pi.sub_apply, map_sub, sub_eq_zero]

theorem map_smul (n : ℕ) (a : ℤ_[ℓ]) (v) : b n (a • v) = (a.toZModPow n).val • b n v := by
  rw [← map_nsmul, h.eq_iff]
  intro i
  rw [Pi.smul_apply, Pi.smul_apply, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, smul_eq_mul, map_mul]

theorem torsion (n : ℕ) (v) : ℓ ^ n • b n v = 0 := by
  rw [← map_nsmul, h.eq_zero]
  intro i
  rw [Pi.smul_apply, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem matrix_ext {A B : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (e : ∀ n v, b n (A *ᵥ v) = b n (B *ᵥ v)) : A = B :=
  Matrix.ext fun i j => ext_of_toZModPow.1 fun n => by simpa using h.eq_iff.1 (e n (Pi.single j 1)) i

theorem map {f : M →+ N} (inj : Function.Injective f) : IsTateBasis fun n => f.comp (b n) :=
  ⟨fun n v => (map_nsmul f ..).symm.trans (congrArg f (h.succ n v)),
    fun n v => (map_eq_zero_iff f inj).trans (h.eq_zero n v)⟩

variable (card : ∀ n, Nat.card {x : M // ℓ ^ n • x = 0} = (ℓ ^ n) ^ 2)

include card

omit h in
theorem finite (n : ℕ) : Finite {x : M // ℓ ^ n • x = 0} := Nat.finite_of_card_ne_zero (card n ▸ NeZero.ne _)

theorem exists_eq {x : M} (hx : ℓ ^ n • x = 0) : ∃ v, b n v = x := by
  have := finite card n
  let f (v : Fin 2 → ZMod (ℓ ^ n)) : {x : M // ℓ ^ n • x = 0} := ⟨_, h.torsion n fun i => (v i).val⟩
  have inj : Function.Injective f := fun v w e => funext fun i => by
    simpa only [map_natCast, ZMod.natCast_zmod_val] using h.eq_iff.1 (congrArg Subtype.val e) i
  obtain ⟨v, e⟩ := (inj.bijective_of_nat_card_le (by simp [card])).2 ⟨x, hx⟩
  exact ⟨_, congrArg Subtype.val e⟩

theorem exists_matrix (f : M →+ M) : ∃ A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ], ∀ n v, f (b n v) = b n (A *ᵥ v) := by
  have each v : ∃ w, ∀ n, b n w = f (b n v) := exists_forall_residues
    (fun _ _ _ e => (h.eq_iff.2 e).symm.trans) (fun n w e => by rw [← h.succ, e, ← map_nsmul, h.succ])
    fun n => h.exists_eq card (by rw [← map_nsmul, h.torsion, map_zero])
  choose w hw using each
  refine ⟨.of fun i j => w (Pi.single j 1) i, fun n v => ?_⟩
  have e : (Matrix.of fun i j => w (Pi.single j 1) i) *ᵥ v = ∑ j, v j • w (Pi.single j 1) := by
    ext i; simp [mulVec, dotProduct, mul_comm]
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [e, map_sum, h.map_smul, map_nsmul, hw]

theorem exists_rep {G : Type} [Group G] [TopologicalSpace G] (f : G → M →+ M) (one : ∀ x, f 1 x = x)
    (mul : ∀ g k x, f (g * k) x = f g (f k x)) (near : ∀ g x, ∀ᶠ k in 𝓝 g, f k x = f g x) :
    ∃ ρ : G →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ], Continuous ρ ∧ ∀ g n v, f g (b n v) = b n (ρ g *ᵥ v) := by
  choose ρ hρ using fun g => h.exists_matrix card (f g)
  refine ⟨⟨⟨ρ, h.matrix_ext fun n v => by rw [← hρ, one, one_mulVec]⟩,
    fun g k => h.matrix_ext fun n v => by simp only [← mulVec_mulVec, ← hρ, mul]⟩, ?_, hρ⟩
  refine continuous_matrix fun i j => continuous_iff_continuousAt.2 fun g => tendsto_iff.2 fun n => ?_
  filter_upwards [near g (b n (Pi.single j 1))] with k e
  rw [hρ, hρ, h.eq_iff] at e
  simpa using e i

theorem matrix_spec {T : Type} [AddCommGroup T] [Module ℤ_[ℓ] T] [Module.Free ℤ_[ℓ] T] [Module.Finite ℤ_[ℓ] T]
    (π : ℕ → T →+ M) (ext : ∀ x y, (∀ n, π n x = π n y) → x = y)
    (smul : ∀ (a : ℤ_[ℓ]) x n, π n (a • x) = (a.appr n : ℤ) • π n x)
    (mem : ∀ x n, ((ℓ ^ n : ℕ) : ℤ) • π n x = 0 ∧ (ℓ : ℤ) • π (n + 1) x = π n x)
    (lift : ∀ y : ℕ → M, (∀ n, ((ℓ ^ n : ℕ) : ℤ) • y n = 0 ∧ (ℓ : ℤ) • y (n + 1) = y n) → ∃ x, ∀ n, π n x = y n)
    (f : Module.End ℤ_[ℓ] T) {F : M →+ M} {A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hA : ∀ n v, F (b n v) = b n (A *ᵥ v))
    (hf : ∀ x n, π n (f x) = F (π n x)) :
    (f = 1 → A = 1) ∧ ∀ t d, f.charpoly = .X ^ 2 - .C t * .X + .C d → A.trace = t ∧ A.det = d := by
  simp only [natCast_zsmul] at smul mem lift
  choose B hB using fun v => lift (b · v) fun n => ⟨h.torsion n v, h.succ n v⟩
  have appr (a : ℤ_[ℓ]) n : (a.toZModPow n).val = a.appr n := ZMod.val_cast_of_lt (a.appr_lt n)
  have bij : Function.Bijective B := by
    refine ⟨fun v w e => funext fun i => ext_of_toZModPow.1 fun n => h.eq_iff.1 (by rw [← hB, e, hB]) i, fun x => ?_⟩
    obtain ⟨v, hv⟩ : ∃ v, ∀ n, b n v = π n x := exists_forall_residues (fun _ _ _ e => (h.eq_iff.2 e).symm.trans)
      (fun n w e => by rw [← h.succ, e, (mem x n).2]) fun n => h.exists_eq card (mem x n).1
    exact ⟨v, ext _ _ fun n => by rw [hB, hv]⟩
  let E : (Fin 2 → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] T := .ofBijective
    ⟨⟨B, fun _ _ => ext _ _ (by simp [hB])⟩, fun _ _ => ext _ _ (by simp [hB, smul, h.map_smul, appr])⟩ bij
  have conj : E.symm.conj f = A.toLin' := LinearMap.ext fun v => E.symm_apply_eq.2 <| ext _ _ fun n =>
    show π n (f (B v)) = π n (B (A *ᵥ v)) by rw [hf, hB, hB, hA]
  refine ⟨fun e => h.matrix_ext fun n v => by rw [← hA, one_mulVec, ← hB, ← hf, e]; rfl, fun t d e => ?_⟩
  rw [← E.symm.charpoly_conj, conj, charpoly_toLin', charpoly_fin_two] at e
  exact ⟨by simpa using congrArg (·.coeff 1) e, by simpa using congrArg (·.coeff 0) e⟩

theorem exists_descent (card' : ∀ n, Nat.card {x : N // ℓ ^ n • x = 0} = (ℓ ^ n) ^ 2) {f : N →+ M}
    (inj : Function.Injective f) :
    ∃ b' : ℕ → (Fin 2 → ℤ_[ℓ]) →+ N, IsTateBasis b' ∧ ∀ n v, f (b' n v) = b n v := by
  have each n v : ∃ y, f y = b n v := by
    have := finite card n
    have k (x : N) (hx : ℓ ^ n • x = 0) : ℓ ^ n • f x = 0 := by rw [← map_nsmul, hx, map_zero]
    obtain ⟨y, e⟩ := ((Subtype.map_injective (q := (ℓ ^ n • · = 0)) k inj).bijective_of_nat_card_le
      (by rw [card, card'])).2 ⟨_, h.torsion n v⟩
    exact ⟨y, congrArg Subtype.val e⟩
  choose y hy using each
  refine ⟨fun n => .mk' (y n) fun _ _ => inj (by simp [hy]), ⟨fun n v => inj ?_, fun n v => ?_⟩, hy⟩
  · simp [hy, h.succ]
  · rw [← h.eq_zero, ← hy, map_eq_zero_iff f inj]; rfl

end FontaineMazurTheory.Inputs.IsTateBasis
