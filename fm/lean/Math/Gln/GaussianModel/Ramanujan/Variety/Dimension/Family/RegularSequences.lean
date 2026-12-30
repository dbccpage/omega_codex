import Mathlib

namespace RamanujanBound.Variety
open Function RingTheory.Sequence Pointwise
variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  {T U : Submonoid R} {I J : Ideal R} {a b : R} {s t : List R}

def RegAt (T : Submonoid R) (M : Type) [AddCommGroup M] [Module R M] (I : Ideal R) (a : R) : Prop :=
  ∀ m : M, a • m ∈ (I • ⊤ : Submodule R M) → ∃ b ∈ T, b • m ∈ (I • ⊤ : Submodule R M)

def SeqAt (T : Submonoid R) (M : Type) [AddCommGroup M] [Module R M] : Ideal R → List R → Prop
  | _, [] => True
  | I, a :: s => RegAt T M I a ∧ SeqAt T M (I ⊔ .span {a}) s

theorem regAt_ring : RegAt T R I a ↔ ∀ m, a * m ∈ I → ∃ b ∈ T, b * m ∈ I := by simp [RegAt]
theorem regAt_bot : RegAt T M ⊥ a ↔ ∀ m : M, a • m = 0 → ∃ b ∈ T, b • m = 0 := by simp [RegAt]

theorem mk_mem_smul_top {m : M} :
    Submodule.Quotient.mk m ∈ (I • ⊤ : Submodule R (M ⧸ (J • ⊤ : Submodule R M))) ↔ m ∈ ((J ⊔ I) • ⊤ : Submodule R M) := by
  rw [Submodule.sup_smul, ← Submodule.comap_map_mkQ, Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  rfl

theorem regAt_quot : RegAt T (M ⧸ (J • ⊤ : Submodule R M)) I a ↔ RegAt T M (J ⊔ I) a := by
  simp only [RegAt, (Submodule.Quotient.mk_surjective _).forall, ← Submodule.Quotient.mk_smul, mk_mem_smul_top]

theorem exists_mem_smul_top (f : M →ₗ[R] N) (surj : ∀ n, ∃ b ∈ T, ∃ m, f m = b • n) {n : N} (h : n ∈ (I • ⊤ : Submodule R N)) :
    ∃ b ∈ T, ∃ m ∈ (I • ⊤ : Submodule R M), f m = b • n := by
  refine Submodule.smul_induction_on h (fun r hr n _ => ?_) ?_
  · obtain ⟨b, hb, m, e⟩ := surj n
    exact ⟨b, hb, r • m, Submodule.smul_mem_smul hr trivial, by rw [map_smul, e, smul_comm]⟩
  · rintro n n' ⟨b, hb, m, hm, e⟩ ⟨b', hb', m', hm', e'⟩
    refine ⟨b * b', mul_mem hb hb', b' • m + b • m', add_mem (Submodule.smul_mem _ _ hm) (Submodule.smul_mem _ _ hm'), ?_⟩
    rw [map_add, map_smul, map_smul, e, e']
    module

theorem regAt_congr (f : M →ₗ[R] N) (inj : ∀ m, f m = 0 → ∃ b ∈ T, b • m = 0) (surj : ∀ n, ∃ b ∈ T, ∃ m, f m = b • n) :
    RegAt T M I a ↔ RegAt T N I a := by
  have up := Submodule.smul_top_le_comap_smul_top I f
  have down {m : M} (h : f m ∈ (I • ⊤ : Submodule R N)) : ∃ b ∈ T, b • m ∈ (I • ⊤ : Submodule R M) := by
    obtain ⟨b, hb, m', hm, e⟩ := exists_mem_smul_top f surj h
    obtain ⟨c, hc, e⟩ := inj (b • m - m') (by simp [e])
    rw [smul_sub, sub_eq_zero] at e
    exact ⟨c * b, mul_mem hc hb, by rw [mul_smul, e]; exact Submodule.smul_mem _ _ hm⟩
  refine ⟨fun h n hn => ?_, fun h m hm => ?_⟩
  · obtain ⟨b, hb, m, e⟩ := surj n
    obtain ⟨c, hc, l⟩ := down (m := a • m) (by rw [map_smul, e, smul_comm]; exact Submodule.smul_mem _ _ hn)
    obtain ⟨d, hd, l⟩ := h (c • m) (by rwa [smul_comm])
    exact ⟨d * c * b, mul_mem (mul_mem hd hc) hb, by simpa [mul_smul, e] using up l⟩
  · obtain ⟨b, hb, l⟩ := h (f m) (by simpa using up hm)
    obtain ⟨c, hc, l⟩ := down (m := b • m) (by simpa)
    exact ⟨c * b, mul_mem hc hb, by rwa [mul_smul]⟩

theorem regAt_equiv (e : M ≃ₗ[R] N) : RegAt T M I a ↔ RegAt T N I a :=
  regAt_congr e.1 (fun m h => ⟨1, one_mem _, by simpa using h⟩) fun n => ⟨1, one_mem _, e.surjective _⟩

variable (T) in
theorem isSMulRegular_iff_regAt (f : M →ₗ[R] N) [IsLocalizedModule T f] : IsSMulRegular (N ⧸ (I • ⊤ : Submodule R N)) a ↔ RegAt T M I a := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, regAt_congr f]
  · refine forall₂_congr fun n _ => ⟨fun h => ⟨1, one_mem _, by simpa⟩, fun ⟨b, hb, h⟩ => ?_⟩
    obtain ⟨u, e⟩ := (IsLocalizedModule.map_units f (⟨b, hb⟩ : T)).exists_left_inv
    have e : u (b • n) = n := congr($e n)
    exact e ▸ Submodule.smul_top_le_comap_smul_top I u h
  · exact fun m h => let ⟨b, e⟩ := (IsLocalizedModule.eq_zero_iff T f).1 h; ⟨b, b.2, e⟩
  · exact fun n => let ⟨⟨m, b⟩, e⟩ := IsLocalizedModule.surj T f n; ⟨b, b.2, m, e.symm⟩

theorem seqAt_iff : SeqAt T M I s ↔ ∀ (i) (h : i < s.length), RegAt T M (I ⊔ .ofList (s.take i)) s[i] := by
  induction s generalizing I with
  | nil => simp [SeqAt]
  | cons a s ih => simp only [List.length_cons, Nat.forall_lt_succ_left']; simp [SeqAt, ih, sup_assoc]

theorem seqAt_append : SeqAt T M I (s ++ t) ↔ SeqAt T M I s ∧ SeqAt T M (I ⊔ .ofList s) t := by
  induction s generalizing I with
  | nil => simp [SeqAt]
  | cons a s ih => simp [SeqAt, ih, sup_assoc, and_assoc]

theorem seqAt_quot : SeqAt T (M ⧸ (J • ⊤ : Submodule R M)) I s ↔ SeqAt T M (J ⊔ I) s := by simp only [seqAt_iff, regAt_quot, sup_assoc]

theorem SeqAt.mono (h : SeqAt T M I s) (l : T ≤ U) : SeqAt U M I s :=
  seqAt_iff.2 fun i hi m hm => (seqAt_iff.1 h i hi m hm).imp fun _ e => ⟨l e.1, e.2⟩

theorem seqAt_of_mem (hT : b ∈ T) (hI : b ∈ I) : SeqAt T M I s :=
  seqAt_iff.2 fun _ _ _ _ => ⟨b, hT, Submodule.smul_mem_smul (Ideal.mem_sup_left hI) trivial⟩

variable (T) in
theorem isWeaklyRegular_iff_seqAt (f : M →ₗ[R] N) [IsLocalizedModule T f] : IsWeaklyRegular N s ↔ SeqAt T M ⊥ s := by
  simp only [isWeaklyRegular_iff, seqAt_iff, isSMulRegular_iff_regAt T f, bot_sup_eq]

theorem weaklyRegular_of_exact {f : M →ₗ[R] N} {g : N →ₗ[R] P} (i : Injective f) (e : Exact f g) (p : Surjective g) (hM : IsWeaklyRegular M s)
    (hP : IsWeaklyRegular P s) : IsWeaklyRegular N s := by
  induction s generalizing M N P with
  | nil => simp
  | cons a s ih =>
    rw [isWeaklyRegular_cons_iff] at hM hP ⊢
    refine ⟨isSMulRegular_of_range_eq_ker i e.linearMap_ker_eq.symm hM.1 hP.1,
      ih ?_ (QuotSMulTop.map_exact a e p) (QuotSMulTop.map_surjective a p) hM.2 hP.2⟩
    simpa using QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last ((LinearMap.exact_zero_iff_injective M f).2 i) e hP.1

theorem weaklyRegular_mul (ha : IsWeaklyRegular M (a :: s)) (hb : IsWeaklyRegular M (b :: s)) : IsWeaklyRegular M (a * b :: s) := by
  rw [isWeaklyRegular_cons_iff] at ha hb ⊢
  have mem (c : R) (m : M) : m ∈ c • (⊤ : Submodule R M) ↔ ∃ n, c • n = m := by simp [Submodule.mem_smul_pointwise_iff_exists]
  have l : (a * b) • (⊤ : Submodule R M) ≤ a • ⊤ := fun m => by rw [mem, mem]; exact fun ⟨n, h⟩ => ⟨b • n, by rwa [← mul_smul]⟩
  have e : b • (⊤ : Submodule R M) = ((a * b) • ⊤ : Submodule R M).comap (LinearMap.lsmul R M a) := by
    ext m
    simp only [mem, Submodule.mem_comap]
    exact exists_congr fun n => by rw [mul_smul]; exact (Injective.eq_iff ha.1).symm
  refine ⟨ha.1.mul hb.1, weaklyRegular_of_exact (f := Submodule.mapQ _ _ _ e.le) ?_ ?_ (Submodule.factor_surjective l) hb.2 ha.2⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, ← e, Submodule.mkQ_map_self]
  · rw [LinearMap.exact_iff, Submodule.ker_mapQ, Submodule.range_mapQ]
    congr 1
    ext m
    exact mem a m

theorem weaklyRegular_powers (h : IsWeaklyRegular M s) (e : List.Forall₂ (fun a b => ∃ n : ℕ, b = a ^ n) s t) : IsWeaklyRegular M t := by
  induction e generalizing M with
  | nil => exact h
  | cons e _ ih =>
    obtain ⟨n, rfl⟩ := e
    rw [isWeaklyRegular_cons_iff] at h
    induction n with
    | zero =>
      have : Subsingleton (QuotSMulTop (1 : R) M) := Submodule.Quotient.subsingleton_iff.2 (one_smul ..)
      rw [pow_zero]
      exact .cons (.one M) ⟨fun _ _ _ _ _ => Subsingleton.elim ..⟩
    | succ n hn => rw [pow_succ]; exact weaklyRegular_mul hn (.cons h.1 (ih h.2))

end RamanujanBound.Variety
