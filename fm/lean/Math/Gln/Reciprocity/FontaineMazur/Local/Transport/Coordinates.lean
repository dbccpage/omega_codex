import Gln.Reciprocity.FontaineMazur.Local.Transport.BoxGroups

noncomputable section

open NumberField Real Filter FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Traces Polynomial Finset

namespace FontaineMazurTheory.Local.Transport

section

variable {R : Type} [CommRing R] (a N : R) (n j : ℕ)

def unipotentPart : R := ∑ i ∈ range (n + 1), j.choose i * (a ^ (n - i) * N ^ i)

theorem dvd_unipotentPart : N ^ (n + 1) ∣ a ^ j * unipotentPart a N n j - a ^ n * (N + a) ^ j := by
  have wide (m : ℕ) (le : m ≤ j + n) (f : ℕ → R) : ∑ i ∈ range (m + 1), f i = ∑ i ∈ range (j + n + 1), if i ≤ m then f i else 0 := by
    rw [← sum_filter]; congr 1; ext; simp; omega
  rw [unipotentPart, add_pow, wide n (by omega), wide j (by omega), mul_sum, mul_sum, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  split_ifs with h h' h'
  · exact ⟨0, by rw [← pow_sub_mul_pow a h, ← pow_sub_mul_pow a h']; ring⟩
  · simp [Nat.choose_eq_zero_of_lt (not_le.1 h')]
  · simpa using (((pow_dvd_pow N (not_le.1 h)).mul_right _).mul_right _).mul_left _
  · simp

theorem dvd_unipotentPart_X {b : R} (e : b = a ^ n) :
    (X - C a) ^ (n + 1) ∣ C (a ^ j) * unipotentPart (C a) (X - C a) n j - C b * X ^ j := by
  have := dvd_unipotentPart (C a) (X - C a) n j
  rwa [sub_add_cancel, ← C_pow, ← C_pow, ← e] at this

theorem exists_mul_unipotentPart : ∃ u v, (a ^ n) ^ (n + 1) = u * unipotentPart a N n j + v * N ^ (n + 1) := by
  obtain ⟨v, hv⟩ : N ∣ a ^ n - unipotentPart a N n j := by
    rw [unipotentPart, sum_range_succ']
    simpa using dvd_sum fun i _ => ((dvd_pow_self N i.succ_ne_zero).mul_left _).mul_left _
  obtain ⟨u, hu⟩ := sub_dvd_pow_sub_pow (a ^ n) (N * v) (n + 1)
  exact ⟨u, v ^ (n + 1), by linear_combination hu + u * hv⟩

end

variable {B : Base} {S : Scale ℕ} {P : ℕ → Points} {β : ∀ k, (P k).Pairing} {E : Elements S β} {A M R : ℕ → Type}
  [∀ k, AddCommGroup (A k)] [∀ k, Module B.Adic (A k)] [S.Moderate A] [∀ k, AddCommGroup (M k)]
  [∀ k, Module B.Adic[X] (M k)] [S.Moderate M] [∀ k, AddCommGroup (R k)] [S.Moderate R] {s : ℝ} {D D' : Radii B}

theorem BoxSystem.exists_moved (𝔅 : BoxSystem B E A s) (fits : Fits D) (fits' : Fits D') (good : 𝔅.Good D)
    {a : 𝓞 B.E} (ne : a ≠ 0) {n : ℕ} {j : ℕ → ℕ} (small : S.Small fun k => log (j k + 1))
    (nil : ∀ c : E.El M, (fun _ => (X - C (algebraMap _ B.Adic a)) ^ (n + 1) : ℕ → B.Adic[X]) • c = 0)
    (ω : E.El M →+ E.El A) [E.IsDefHom ω] (inj : Function.Injective ω)
    (linear : ∀ (b : ℕ → B.Adic) c, ω ((fun k => C (b k)) • c) = b • ω c)
    (stable : ∀ c, ω c ∈ 𝔅.box D → ω ((fun _ : ℕ => (X : B.Adic[X])) • c) ∈ 𝔅.box D)
    (Z : AddSubgroup (E.El fun k => A k × R k)) (W : AddSubgroup (E.El R)) [E.IsDef Z] [E.IsDef W]
    (total : ∀ c, ω c ∈ 𝔅.box D → ∃ w ∈ W, E.pair (ω ((fun k => (X ^ j k : B.Adic[X])) • c)) w ∈ Z)
    (kernel : ∀ m, E.pair m 0 ∈ Z → m ∈ 𝔅.box D') :
    ∃ Y, E.IsDef Y ∧ Y ≤ ω.range ⊓ 𝔅.box D ∧ (∀ y ∈ Y, (fun k => algebraMap _ B.Adic a ^ j k) • y ∈ 𝔅.box D') ∧
      E.dim (ω.range ⊓ 𝔅.box D) ≤ E.dim Y + E.dim W := by
  set α := algebraMap _ B.Adic a with hα
  let F : ℕ → B.Adic[X] := fun k => X ^ j k
  let U : ℕ → B.Adic[X] := fun k => unipotentPart (C α) (X - C α) n (j k)
  let N : ℕ → B.Adic[X] := fun _ => X - C α
  have keeps {c} (h : ω c ∈ 𝔅.box D) : ω (U • c) ∈ 𝔅.box D := by
    have pow (i : ℕ) : ω (N ^ i • c) ∈ 𝔅.box D := by
      induction i with
      | zero => simpa
      | succ i ih =>
        rw [pow_succ', mul_smul]
        erw [sub_smul (fun _ : ℕ => (X : B.Adic[X])) fun _ => C α]
        rw [map_sub, linear]
        exact sub_mem (stable _ ih) (𝔅.const_smul_mem fits a ih)
    have : U = ∑ i ∈ range (n + 1), (fun k => C (algebraMap (𝓞 B.E) B.Adic ((j k).choose i))) *
        ((fun _ => C (algebraMap _ B.Adic (a ^ (n - i)))) * N ^ i) := by
      funext k; simp [U, N, unipotentPart, hα]
    rw [this, Finset.sum_smul, map_sum]
    refine sum_mem fun i _ => ?_
    rw [mul_smul, mul_smul, linear, linear]
    refine 𝔅.smul_mem (T := 0) fits fits ⟨_, small.const_mul i, fun k w => ?_⟩ (by simp) (𝔅.const_smul_mem fits _ (pow i))
    rw [← B.norm_emb_apply, Pi.zero_apply, mul_zero, zero_add, exp_nat_mul, exp_log (by positivity)]
    simp only [map_natCast, Pi.natCast_apply, Complex.norm_natCast]
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
  obtain ⟨V, _, mem⟩ : ∃ V : AddSubgroup (E.El fun k => M k × R k), E.IsDef V ∧ ∀ c w, E.pair c w ∈ V ↔
      (ω c ∈ 𝔅.box D ∧ w ∈ W) ∧ E.pair (ω (F • c)) w ∈ Z :=
    ⟨E.prod ((𝔅.box D).comap ω) W ⊓ Z.comap (E.both (ω.comp ((times E M F).comp E.fst)) E.snd), inferInstance, by simp⟩
  have zero {z} (h : z ∈ V ⊓ E.snd.ker) : ω (E.fst z) ∈ 𝔅.box D ∧ ω (F • E.fst z) ∈ 𝔅.box D' := by
    have := (mem _ _).1 (show E.pair (E.fst z) (E.snd z) ∈ V by simpa using h.1)
    rw [show E.snd z = 0 from h.2] at this
    exact ⟨this.1.1, kernel _ this.2⟩
  refine ⟨(V ⊓ E.snd.ker).map (ω.comp ((times E M U).comp E.fst)), inferInstance, ?_, ?_, ?_⟩
  · rintro _ ⟨z, h, rfl⟩; exact ⟨⟨_, rfl⟩, keeps (zero h).1⟩
  · rintro _ ⟨z, h, rfl⟩
    let p : ℕ → B.Adic[X] := fun k => C (α ^ j k)
    let p' : ℕ → B.Adic[X] := fun _ => C (algebraMap _ B.Adic (a ^ n))
    have : (p * U - p' * F) • E.fst z = 0 := by
      refine smul_eq_zero_of_dvd E (fun k => ?_) (nil (E.fst z))
      exact dvd_unipotentPart_X α n (j k) (map_pow _ a n)
    rw [sub_smul, sub_eq_zero, mul_smul, mul_smul] at this
    simp only [AddMonoidHom.comp_apply, times_apply]
    rw [← linear, this, linear]
    exact 𝔅.const_smul_mem fits' _ (zero h).2
  · have h₁ := E.dim_le_of_surjOn V (ω.range ⊓ 𝔅.box D) (ω.comp E.fst) <| by
      rintro _ ⟨⟨c, rfl⟩, h⟩
      obtain ⟨w, hw, hz⟩ := total c h
      exact ⟨E.pair c w, (mem _ _).2 ⟨⟨h, hw⟩, hz⟩, by simp⟩
    have h₂ : E.dim (V.map E.snd) ≤ E.dim W :=
      E.dim_mono (AddSubgroup.map_le_iff_le_comap.2 (E.forall_pair.2 fun c w h => by simpa using ((mem c w).1 h).1.2))
    rw [E.dim_map (V ⊓ E.snd.ker)]
    · linarith [E.dim_map_add V E.snd]
    intro z h e
    replace e : U • E.fst z = 0 := inj (by simpa using e)
    choose u v eq using fun k => exists_mul_unipotentPart (C α) (X - C α) n (j k)
    have eq : (fun _ : ℕ => C ((α ^ n) ^ (n + 1))) = u * U + v * fun _ => (X - C α) ^ (n + 1) :=
      funext fun k => by simpa only [U, Pi.add_apply, Pi.mul_apply, map_pow] using eq k
    have := good.eq_zero fits (pow_ne_zero (n + 1) (pow_ne_zero n (algebraMap_ne_zero B ne))) (zero h).1
      (by rw [← linear, eq, add_smul, mul_smul, mul_smul, e, nil]; simp)
    exact E.prod_ext (inj (by simpa using this)) (by simpa using h.2)

end FontaineMazurTheory.Local.Transport
