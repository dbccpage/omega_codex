import Gln.PCurvature.GrothendieckKatz.Basic.Defs

noncomputable section

open Filter

namespace GrothendieckKatz.Independence

variable {Q : Type} [AddCommGroup Q]

def SaturatedIn (M N : Set Q) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ y ∈ N, p • y ∈ M → y ∈ M

section Noetherian

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Module R Q] {M : Submodule R Q}

theorem exists_stationary (hM : M.FG) {K : ℕ → Submodule R Q} (hK : Monotone K) :
    ∃ m, ∀ j ≥ m, ∀ y ∈ M, y ∈ K j → y ∈ K m := by
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.2 (isNoetherian_of_fg_of_noetherian M hM)
    ⟨fun j => (K j).comap M.subtype, fun _ _ h => Submodule.comap_mono (hK h)⟩
  refine ⟨m, fun j hj y hy h => ?_⟩
  have hle : (K j).comap M.subtype ≤ (K m).comap M.subtype := (hm j hj).ge
  exact @hle ⟨y, hy⟩ h

theorem saturatedIn_of_fg (hM : M.FG) (K : Submodule R Q) : SaturatedIn (K : Set Q) M := by
  have mono {a b : ℕ} (h : a ∣ b) {y : Q} (hy : a • y ∈ K) : b • y ∈ K := by
    obtain ⟨c, rfl⟩ := h
    rw [mul_nsmul]
    exact nsmul_mem hy c
  obtain ⟨m, hm⟩ := exists_stationary hM
    (K := fun j => K.comap (j.factorial • (LinearMap.id : Q →ₗ[R] Q)))
    fun _ _ h _ hy => mono (Nat.factorial_dvd_factorial h) hy
  filter_upwards [eventually_gt_atTop m] with p hlt hp y hy hpy
  have hmy : m.factorial • y ∈ K := hm p hlt.le y hy (mono (Nat.dvd_factorial hp.pos le_rfl) hpy)
  obtain ⟨a, b, e⟩ : IsCoprime (p : R) m.factorial := (hp.coprime_factorial_of_lt hlt).cast
  rw [← one_smul R y, ← e, add_smul, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul]
  exact K.add_mem (K.smul_mem a hpy) (K.smul_mem b hmy)

theorem eventually_saturated_chain (hM : M.FG) {K : ℕ → Submodule R Q} (hK : Monotone K) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j, ∀ y ∈ M, p • y ∈ K j → y ∈ K j := by
  obtain ⟨m, hm⟩ := exists_stationary hM hK
  filter_upwards [(Set.finite_Iic m).eventually_all.2 fun j _ => saturatedIn_of_fg hM (K j)]
    with p h hp j y hy hpy
  rcases le_total j m with hj | hj
  · exact h j hj hp y hy hpy
  · exact hK hj (h m (Set.mem_Iic.2 le_rfl) hp y hy (hm j hj _ (nsmul_mem hy p) hpy))

theorem exists_stable_saturatedIn (hM : M.FG) (T : Module.End R Q) :
    ∃ N : Submodule R Q, M ≤ N ∧ N.map T ≤ N ∧ SaturatedIn (M : Set Q) N := by
  obtain ⟨F, hzero, hsucc⟩ : ∃ F : ℕ → Submodule R Q,
      F 0 = M ∧ ∀ j, F (j + 1) = F j ⊔ M.map (T ^ (j + 1)) :=
    ⟨fun j => j.rec M fun j N => N ⊔ M.map (T ^ (j + 1)), rfl, fun _ => rfl⟩
  have hF : Monotone F := monotone_nat_of_le_succ fun j => le_sup_left.trans (hsucc j).ge
  have hT (j : ℕ) : (F j).map T ≤ F (j + 1) := by
    induction j with
    | zero => simp [hsucc, hzero]
    | succ j ih =>
      rw [hsucc (j + 1), pow_succ' T (j + 1), Module.End.mul_eq_comp, Submodule.map_comp]
      conv_lhs => rw [hsucc, Submodule.map_sup]
      exact sup_le_sup_right ih _
  have hK : Monotone fun j => (F j).comap (T ^ (j + 1)) := monotone_nat_of_le_succ fun j y hy => by
    rw [Submodule.mem_comap, pow_succ' T (j + 1)]
    exact hT j (Submodule.mem_map_of_mem hy)
  refine ⟨⨆ j, F j, le_iSup_of_le 0 hzero.ge, ?_, ?_⟩
  · rw [Submodule.map_iSup]
    exact iSup_le fun j => le_iSup_of_le _ (hT j)
  filter_upwards [eventually_saturated_chain hM hK] with p h hp y hy hpy
  obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed F hF.directed_le).1 hy
  induction j with
  | zero => exact hzero.le hj
  | succ j ih =>
    obtain ⟨a, ha, _, ⟨z, hz, rfl⟩, rfl⟩ := Submodule.mem_sup.1 ((hsucc j).le hj)
    refine ih (add_mem ha (h hp j z hz ?_))
    rw [Submodule.mem_comap, map_nsmul, ← (F j).add_mem_iff_right (nsmul_mem ha p), ← smul_add]
    exact hF j.zero_le (hzero.ge hpy)

end Noetherian

variable {L ι : Type} [Field L] [Module L Q] [Fintype ι] [DecidableEq ι]

def integralImage (π : Matrix ι ι L →ₗ[L] Q) (s : Set L) : Set Q :=
  {y | ∃ X : Matrix ι ι L, (∀ i j, X i j ∈ Algebra.adjoin ℤ s) ∧ π X = y}

theorem saturatedIn_insert (π : Matrix ι ι L →ₗ[L] Q) {s : Set L} (hs : s.Finite) (x : L) :
    SaturatedIn (integralImage π s) (integralImage π (insert x s)) := by
  let B := Algebra.adjoin ℤ s
  have : IsNoetherianRing B := isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨s, hs, rfl⟩)
  let φ : Matrix ι ι B →ₗ[B] Q := π.restrictScalars B ∘ₗ (Algebra.linearMap B L).mapMatrix
  have hφ : integralImage π s = LinearMap.range φ := Set.ext fun y =>
    ⟨fun ⟨X, hX, e⟩ => ⟨Matrix.of fun i j => ⟨X i j, hX i j⟩, e⟩,
      fun ⟨X, e⟩ => ⟨X.map Subtype.val, fun i j => (X i j).2, e⟩⟩
  obtain ⟨N, hle, hx, hN⟩ := exists_stable_saturatedIn (Submodule.fg_range φ)
    ((LinearMap.lsmul L Q x).restrictScalars B)
  have hsmul (c : L) (hc : c ∈ Algebra.adjoin ℤ (insert x s)) : ∀ y ∈ N, c • y ∈ N := by
    induction hc using Algebra.adjoin_induction with
    | mem c hc =>
      rcases hc with rfl | hc
      · exact fun y hy => hx (Submodule.mem_map_of_mem hy)
      · exact fun y hy => N.smul_mem ⟨c, Algebra.subset_adjoin hc⟩ hy
    | algebraMap r => exact fun y hy => N.smul_mem ⟨_, B.algebraMap_mem r⟩ hy
    | add a b _ _ ha hb => exact fun y hy => add_smul a b y ▸ N.add_mem (ha y hy) (hb y hy)
    | mul a b _ _ ha hb => exact fun y hy => mul_smul a b y ▸ ha _ (hb y hy)
  rw [hφ]
  filter_upwards [hN] with p h hp
  rintro _ ⟨X, hX, rfl⟩
  refine h hp _ ?_
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine N.sum_mem fun i _ => N.sum_mem fun j _ => ?_
  rw [← mul_one (X i j), ← smul_eq_mul, ← Matrix.smul_single, map_smul]
  refine hsmul _ (hX i j) _ (hle (hφ.subset ⟨_, fun a b => ?_, rfl⟩))
  rw [Matrix.single_apply]
  split_ifs
  exacts [one_mem _, zero_mem _]

theorem saturatedIn_union (π : Matrix ι ι L →ₗ[L] Q) {s t : Set L} (hs : s.Finite) (ht : t.Finite) :
    SaturatedIn (integralImage π s) (integralImage π (t ∪ s)) := by
  induction t, ht using Set.Finite.induction_on with
  | empty =>
    rw [Set.empty_union]
    exact .of_forall fun _ _ _ hy _ => hy
  | @insert x t _ ht ih =>
    rw [Set.insert_union]
    filter_upwards [ih, saturatedIn_insert π (ht.union hs) x] with p h h' hp y hy hpy
    have ⟨X, hX, e⟩ := hpy
    exact h hp y (h' hp y hy
      ⟨X, fun i j => Algebra.adjoin_mono Set.subset_union_right (hX i j), e⟩) hpy

theorem eventually_congr_mem {B : Subalgebra ℤ L} (hB : B.FG) (𝔥 : Submodule L (Matrix ι ι L))
    {X : ℕ → Matrix ι ι L} (hX : ∀ p i j, X p i j ∈ B)
    (h : ∀ ℓ : Matrix ι ι L →ₗ[L] L, (∀ N ∈ 𝔥, ℓ N = 0) → ZeroModP fun p => ℓ (X p)) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∃ N ∈ 𝔥, ∀ i j, ∃ b ∈ B, X p i j = N i j + p * b := by
  obtain ⟨s, rfl⟩ := hB
  obtain ⟨σ, hσ⟩ := 𝔥.mkQ.exists_rightInverse_of_surjective 𝔥.range_mkQ
  have hentry (a : ι × ι) : ∃ t : Finset L, ∀ᶠ p : ℕ in atTop, p.Prime →
      ∃ r ∈ Algebra.adjoin ℤ (t : Set L), σ (𝔥.mkQ (X p)) a.1 a.2 = p * r := by
    obtain ⟨_, p₀, ⟨t, rfl⟩, hp₀⟩ := h (Matrix.entryLinearMap L L a.1 a.2 ∘ₗ σ ∘ₗ 𝔥.mkQ)
      fun N hN => by simp [(Submodule.Quotient.mk_eq_zero 𝔥).2 hN]
    exact ⟨t, eventually_atTop.2 ⟨p₀, hp₀⟩⟩
  choose t ht using hentry
  filter_upwards [eventually_all.2 ht, saturatedIn_union 𝔥.mkQ s.finite_toSet
    (Set.finite_iUnion fun a => (t a).finite_toSet)] with p hdiv hsat hp
  choose Y hY eY using fun i j => hdiv (i, j) hp
  have e : 𝔥.mkQ (X p) = p • 𝔥.mkQ (Matrix.of Y) := by
    have hlift : σ (𝔥.mkQ (X p)) = p • Matrix.of Y :=
      Matrix.ext fun i j => (eY i j).trans (nsmul_eq_mul p (Y i j)).symm
    rw [← map_nsmul, ← hlift]
    exact (LinearMap.congr_fun hσ _).symm
  obtain ⟨Z, hZ, eZ⟩ := hsat hp _ ⟨Matrix.of Y, fun i j => Algebra.adjoin_mono
    (fun _ hz => .inl (Set.mem_iUnion.2 ⟨(i, j), hz⟩)) (hY i j), rfl⟩ ⟨X p, hX p, e⟩
  rw [← eZ, ← map_nsmul] at e
  refine ⟨X p - p • Z, (Submodule.Quotient.eq 𝔥).1 e, fun i j => ⟨Z i j, hZ i j, ?_⟩⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul, sub_add_cancel]

end GrothendieckKatz.Independence
