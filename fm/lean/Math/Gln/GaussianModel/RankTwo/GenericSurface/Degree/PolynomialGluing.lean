import Gln.GaussianModel.RankTwo.GenericSurface.Degree.RankModuloDivisor

namespace RankTwoForms.Degree
open GaussianFoundations Maass Planes Polynomial Filter Finset
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι : Type} [Finite ι] {F : Frame W (.N τ)} {v v' n θ : ℝ} {p : RayPrime}

noncomputable def spread (v θ : ℝ) (p : ℕ) (b : ℤ) (i : τ) (f : ℤ[X]) : ℤ[X] :=
  (1 - (X - C b) ^ (p - 1)) ^ (dim v i + dim θ i) * form (dim v i) (X - C b) (C (p : ℤ)) f

theorem tame_spread (v θ p b) : Tame (spread (τ := τ) v θ p b) := .mul (.pow _ ((short_dim v).add (short_dim θ))) (.form (short_dim v) ..)

theorem exists_restriction (o : 0 < θ) (v n) (a b : Fin p) (z : ℤ) {A : L.Sub ι} (c : Clear F A) : ∃ U, Tame U ∧
    (∀ i : τ, ∀ k < dim v i, (spread v θ p b i (X ^ k)).comp (C (p : ℤ) * X + C (a + p * z : ℤ)) = C (p : ℤ) ^ dim v i * U i (X ^ k)) ∧
    letI 𝒜 := residues F (modulus_power (p := p) o)
    ∀ y, if b = a then 𝒜.op v n U y ∈ 𝒜.polys n (red _ A) → 𝒜.jet v n z y ∈ 𝒜.polys n (red _ A) else 𝒜.op v n U y = 0 := by
  have one : p.1 - 1 ≠ 0 := by have := p.2.two_le; omega
  obtain rfl | ne := eq_or_ne b a
  · have s := (short_dim (τ := τ) v).add (short_dim θ)
    refine ⟨_, (Tame.taylor z).mul (.pow (1 - (C (p : ℤ) * (X + C z)) ^ (p.1 - 1)) s), fun i k l => ?_, fun y => (ite_eq_left rfl).mpr ?_⟩
    · have : C (p : ℤ) * X + C (b + p * z : ℤ) - C (b : ℤ) = C (p : ℤ) * (X + C z) := by simp; ring
      simp only [spread, form_X_pow l.le, mul_comp, pow_comp, sub_comp, one_comp, X_comp, C_comp, this, taylor_X_pow, ← pow_mul_pow_sub (C (p : ℤ)) l.le, mul_pow _ _ k]
      ring
    · exact (kills_prime F p o).cancel one_ne_zero (short_dim θ) s (fun _ _ => by simpa using RingClosed.one)
        (by simpa [coeff_zero_eq_eval_zero] using dvd_pow (dvd_mul_right ..) one) (c.stable_mod _) (.taylor z)
  obtain ⟨g, e⟩ : C (p : ℤ) ∣ 1 - (C (p : ℤ) * X + C (a + p * z : ℤ) - C (b : ℤ)) ^ (p.1 - 1) := by
    have := Fact.mk p.2
    have h := congr(C $(ZMod.pow_card_sub_one_eq_one (p := p) (a := a - b) (by simpa [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, Fin.val_inj] using ne.symm)))
    rw [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span, ← ZMod.ker_intCastRingHom, ← ker_mapRingHom]
    simpa [sub_eq_zero] using h.symm
  have t := ((Tame.form (short_dim (τ := τ) v) (C (p : ℤ) * X + C (a + p * z : ℤ) - C (b : ℤ)) (C (p : ℤ))).mul (.pow g ((short_dim v).add (short_dim θ)))).mul (.pow (C (p : ℤ)) (short_dim θ))
  refine ⟨_, t, fun i k l => ?_, fun y => (ite_eq_right ne).mpr ((kills_prime F p o).eq_zero t (by simp))⟩
  simp only [spread, form_X_pow l.le, mul_comp, pow_comp, sub_comp, one_comp, X_comp, C_comp, e, mul_pow, pow_add (C (p : ℤ)), mul_assoc]

theorem sum_rank_le {A : ℤ → L.Sub ι} (c : ∀ z, Clear F (A z)) (v0 : 0 ≤ v) (o : 0 < θ) (l : p * (v + θ) < v') (Z : Fin p → Finset ℤ) :
    ∑ b, (residues F (modulus_power (p := p) o)).rank v n (Z b) (fun z => red _ (A (b + p * z))) ≤
      (admissibleAction F).rank v' n (univ.biUnion fun b => (Z b).image fun z : ℤ => b + p * z) A := by
  have m := modulus_power (W := W) (p := p) o
  choose U t e H using fun (a b : Fin p) (z : ℤ) => exists_restriction o v n a b z (c (a + p * z))
  let u a z := Lin.Map.cotuple fun b => (admissibleAction F).op (ι := ι) v n (U a b z)
  let P := ((admissibleAction F).polys v (⊤ : L.Sub ι)).right (Fin p)
  let K := P ⊓ univ.inf fun a => (Z a).inf fun z => (u a z).preimage ((admissibleAction F).polys n (A (a + p * z)))
  have sum {L : Lin} {n} (f : Fin p → L.Map (Blocks v × ι) (Blocks n × ι)) y : Lin.Map.cotuple f y = ∑ b, f b fun i => y (b, i) := by ext; simp
  have top : red _ P = _ := (Lax.map_right ..).trans (congrArg _ (red_polys_top m))
  suffices red _ K ≤ .pi fun b => (residues F m).kern v n (Z b) fun z => red _ (A (b + p * z)) by
    refine (excess_pi₂ ..).ge.trans <| (excess_mono₃ top.ge this).trans <| (Spec.excess_spec_le ..).trans <|
      excess_le_of_map (.cotuple fun b : Fin p => (admissibleAction F).op v v' (spread v θ p b)) fun y i => ?_
    simp only [K, u, Lin.Sub.mem_inf, Lin.Sub.mem_finsetInf, Lin.Map.mem_preimage, sum, Act.mem_kern]
    refine ⟨sum_mem fun _ _ => Act.op_top _ (tame_spread ..), fun h => ⟨i, fun a _ z j => ?_⟩⟩
    rw [← (admissibleAction F).op_id (y := ∑ _, _) (sum_mem fun b _ => Act.op_top _ (t a b z))]
    refine (c _).cancel (g := C (p : ℤ)) (by simpa using p.2.ne_zero) (short_dim v) .id ?_
    convert (admissibleAction F).op_mem (n := n) (.subst (C (p : ℤ) * X)) (c _).stable (h.2 _ (mem_biUnion.2 ⟨a, mem_univ a, mem_image_of_mem _ j⟩)) using 1
    simp only [map_sum]
    refine sum_congr rfl fun b _ => ?_
    have s := Tame.id.mul (.pow (C (p : ℤ)) (short_dim (τ := τ) v))
    have r := (Tame.taylor (a + p * z)).comp ((Tame.cut (dim v')).comp (tame_spread (τ := τ) v θ p b))
    have k := (admissibleAction F).kills_zero (c := 0)
    rw [k.op_op s (t ..) (.of_forall fun _ _ => null_of_dvd ((dvd_mul_right ..).mul_left _)), Act.op_op _ (.taylor _) (tame_spread ..),
      k.op_op (.subst _) r (.of_forall fun _ _ => null_of_dvd (by rw [mul_comp, X_pow_comp, mul_pow]; exact (dvd_mul_left ..).mul_right _))]
    refine k.congr (s.comp (t ..)) ((Tame.subst _).comp r) ((eventually_dim v0 o.le l).mono fun i le k lt => ?_)
    rw [← e _ _ _ i k lt, cut_eq]
    · simp [taylor_apply, comp_assoc]
    grw [spread, form_X_pow lt.le, natDegree_mul_le, natDegree_mul_le, natDegree_pow_le, natDegree_sub_le, ← le]
    simp only [natDegree_pow, natDegree_X_sub_C, natDegree_C, natDegree_one, zero_max]
    nlinarith [Nat.sub_add_cancel p.2.one_le]
  refine fun y h => Lin.Sub.mem_pi.2 fun a => Act.mem_kern.2 ⟨Lin.Sub.mem_right.1 (top.le (Lax.mono _ inf_le_left h)) a, fun z i => (ite_eq_left rfl).mp (H a a z _) ?_⟩
  have k : Lifts _ (u a z) (.cotuple fun b => (residues F m).op v n (U a b z)) := .comp (.ofMat _) (.pi fun b => lifts F m (t a b z))
  have := k.preimage _ (Lax.mono _ (inf_le_of_right_le ((inf_le (mem_univ a)).trans (inf_le i))) h)
  rwa [Lin.Map.mem_preimage, (c _).red_polys m, sum, Fintype.sum_eq_single a fun b ne => (ite_eq_right ne).mp (H a b z _)] at this

end RankTwoForms.Degree
