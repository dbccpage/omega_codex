import Gln.PadicHodgeTheory.PeriodRings.ResidueFieldInertia

open WittVector
noncomputable section
namespace PeriodRingTheory

theorem isHausdorff_pi {W M ι : Type} [CommRing W] [AddCommGroup M] [Module W M]
    (I : Ideal W) [IsHausdorff I M] : IsHausdorff I (ι → M) :=
  ⟨fun x hx => funext fun i => IsHausdorff.haus' (I := I) _ fun n => SModEq.zero.2
    (Submodule.smul_top_le_comap_smul_top _ (LinearMap.proj i : (ι → M) →ₗ[W] M)
      (SModEq.zero.1 (hx n)))⟩

theorem exists_fixed_of_trace {G A M : Type} [Group G] [CommRing A] [AddCommGroup M] [Module A M]
    (I : Ideal A) [IsPrecomplete I M] [IsHausdorff I M] (σ : G → A →+* A) (T : G →* AddMonoid.End M)
    (hT : ∀ g a v, T g (a • v) = σ g a • T g v) (hσ : ∀ g, I ≤ I.comap (σ g))
    (J : Subgroup G) [hJ : J.Normal]
    (htr : ∀ v n, (∀ j ∈ J, T j v = v) → ∀ N : Subgroup G,
      (∀ g, g ∈ N ↔ T g v - v ∈ (I ^ n • ⊤ : Submodule A M)) →
      ∃ (_ : Fintype (G ⧸ N)) (a : A), (∀ g ∈ N, σ g a = a) ∧ ∑ γ : G ⧸ N, σ γ.out a = 1)
    (v₀ : M) (hv₀ : ∀ j ∈ J, T j v₀ = v₀) (h₀ : ∀ g, T g v₀ - v₀ ∈ (I • ⊤ : Submodule A M)) :
    ∃ v, v - v₀ ∈ (I • ⊤ : Submodule A M) ∧ ∀ g, T g v = v := by
  let P (n : ℕ) : Submodule A M := I ^ n • ⊤
  have hP : ∀ g n, ∀ v ∈ P n, T g v ∈ P n := fun g n v hv =>
    Submodule.smul_induction_on hv
      (fun a ha w _ => hT g a w ▸ Submodule.smul_mem_smul
        ((Ideal.pow_right_mono (hσ g) n).trans (Ideal.le_comap_pow _ n) ha) trivial)
      fun x y hx hy => map_add (T g) x y ▸ add_mem hx hy
  have mul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v => by simp
  have step : ∀ n v, (∀ j ∈ J, T j v = v) ∧ (∀ g, T g v - v ∈ P (n + 1)) →
      ∃ w, ((∀ j ∈ J, T j w = w) ∧ ∀ g, T g w - w ∈ P (n + 1 + 1)) ∧ w - v ∈ P (n + 1) := by
    intro n v ⟨hv, hn⟩
    let N : Subgroup G :=
      { carrier := {g | T g v - v ∈ P (n + 2)}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by simpa using add_mem (hP a _ _ hb) ha
        inv_mem' := fun {a} ha => by simpa [← mul] using neg_mem (hP a⁻¹ _ _ ha) }
    obtain ⟨_, a, ha, h1⟩ := htr v (n + 2) hv N fun _ => .rfl
    refine ⟨∑ γ : G ⧸ N, T γ.out (a • v), ⟨fun j hj => ?_, fun g => ?_⟩, ?_⟩
    · rw [map_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have hj' := hJ.conj_mem' j hj γ.out
      rw [← mul, show j * γ.out = γ.out * (γ.out⁻¹ * j * γ.out) by group, mul, hT _ a,
        hv _ hj', ha _ (show T _ v - v ∈ P _ from (sub_eq_zero.2 (hv _ hj')).symm ▸ zero_mem _)]
    · have := sum_coset (N := N) (fun g => (P (n + 2)).mkQ (T g (a • v))) (fun g m hm =>
        (Submodule.Quotient.eq _).2 (by
          rw [mul, ← map_sub, hT m, ha m hm, ← smul_sub]
          exact hP _ _ _ (Submodule.smul_mem _ _ hm))) g
      rw [← map_sum, ← map_sum] at this
      simpa only [map_sum, mul] using (Submodule.Quotient.eq _).1 this
    · have : v = ∑ γ : G ⧸ N, σ γ.out a • v := by rw [← Finset.sum_smul, h1, one_smul]
      rw [congrArg (_ - ·) this, ← Finset.sum_sub_distrib]
      exact sum_mem fun γ _ => by
        rw [hT, ← smul_sub]
        exact Submodule.smul_mem _ _ (hn _)
  choose! f hf using step
  let x : ℕ → M := fun n => Nat.rec v₀ f n
  have hx : ∀ n, (∀ j ∈ J, T j (x n) = x n) ∧ ∀ g, T g (x n) - x n ∈ P (n + 1) := fun n => by
    induction n with
    | zero => exact ⟨hv₀, by simpa [P, x] using h₀⟩
    | succ n ih => exact (hf n _ ih).1
  have anti : ∀ n, P (n + 1) ≤ P n := fun n =>
    Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ)
  obtain ⟨v, hv⟩ := IsPrecomplete.prec' (I := I) x <| (AdicCompletion.isAdicCauchy_iff I M x).2
    fun n => (SModEq.sub_mem.2 (anti n (hf n _ (hx n)).2)).symm
  have hv' : ∀ n, v - x n ∈ P n := fun n => SModEq.sub_mem.1 (hv n).symm
  refine ⟨v, by simpa [P, x] using add_mem (hv' 1) (hf 0 _ (hx 0)).2, fun g => ?_⟩
  refine sub_eq_zero.1 (IsHausdorff.haus' (I := I) _ fun n => SModEq.zero.2 ?_)
  convert sub_mem (add_mem (hP g _ _ (hv' n)) (anti n ((hx n).2 g))) (hv' n) using 1
  rw [map_sub]
  abel

variable (p : ℕ) [Fact p.Prime] (O K : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "R" => AlgClosureIntegers O K

variable {p O K}

theorem exists_trace_one {U : Subgroup (GalK K)} (hU : IsOpen (U : Set (GalK K))) {N : Subgroup U}
    (hN : IsOpen (N : Set U)) [Fintype (U ⧸ N)] (hI : ∀ g : U, g.1 ∈ inertia O K → g ∈ N) :
    ∃ a : Ainf p R, (∀ g ∈ N, map (tiltGaloisAction₂ p O K g.1) a = a) ∧
      ∑ γ : U ⧸ N, map (tiltGaloisAction₂ p O K γ.out.1) a = 1 := by
  obtain ⟨x, hx, hs⟩ := exists_kbar_sum (p := p) hU hN hI (fun _ => 1) fun _ h =>
    one_ne_zero (α := PreTilt R p) (congrArg Subtype.val h)
  let F (g : U) : Ainf p R := teichmuller p (g.1 • x.1)
  have hF : ∀ g : U, ∀ y, map (tiltGaloisAction₂ p O K g.1) (teichmuller p y) = teichmuller p (g.1 • y) :=
    fun g y => map_teichmuller _ _ _
  have hfix : ∀ g : U, map (tiltGaloisAction₂ p O K g.1) (∑ γ : U ⧸ N, F γ.out) = ∑ γ : U ⧸ N, F γ.out := by
    intro g
    refine .trans ?_ (sum_coset F (fun g n hn => ?_) g)
    · simp only [F, map_sum, hF, Subgroup.coe_mul, mul_smul]
    · simp only [F, Subgroup.coe_mul, mul_smul, show n.1 • x.1 = x.1 from congrArg Subtype.val (hx n hn)]
  obtain ⟨u, hu⟩ := hs.isUnit.map (kbar p O K).val
  obtain ⟨b, hb⟩ : IsUnit (∑ γ : U ⧸ N, F γ.out) := (mkUnit (a := u) (A := ∑ γ : U ⧸ N, F γ.out) (by
    rw [← constantCoeff_apply, hu, map_sum constantCoeff]
    simp [F])).isUnit
  have hb' : ∀ g : U, map (tiltGaloisAction₂ p O K g.1) b.inv = b.inv := fun g =>
    Units.eq_inv_of_mul_eq_one_left (by rw [hb, ← hfix g, ← map_mul, ← hb, b.val_inv, map_one])
  refine ⟨teichmuller p x.1 * b.inv, fun g hg => ?_, ?_⟩
  · rw [map_mul, hb', hF, show g.1 • x.1 = x.1 from congrArg Subtype.val (hx g hg)]
  · simp only [map_mul, hb', hF, ← Finset.sum_mul]
    exact hb ▸ b.val_inv

theorem exists_witt_fixed {H : Subgroup (GalK K)} (hH : IsOpen (H : Set (GalK K))) {d : ℕ}
    (u : H → Matrix (Fin d) (Fin d) (Ainf p R))
    (hmul : ∀ g g', u (g * g') = u g * (u g').map (map (tiltGaloisAction₂ p O K g.1)))
    (hI : ∀ g : H, g.1 ∈ inertia O K → u g = 1)
    (hc : ∀ n : ℕ, ∀ᶠ g in nhds 1, ∃ Y, (p : Ainf p R) ^ n • Y = u g - 1)
    (h1 : ∀ g, ∃ Y, (p : Ainf p R) • Y = u g - 1) :
    ∃ V : Matrix (Fin d) (Fin d) (Ainf p R), IsUnit V.det ∧
      ∀ g, u g * V.map (map (tiltGaloisAction₂ p O K g.1)) = V := by
  let I := Ideal.span {(p : Ainf p R)}
  have mem : ∀ (n : ℕ) (X : Matrix (Fin d) (Fin d) (Ainf p R)),
      X ∈ (I ^ n • ⊤ : Submodule (Ainf p R) _) ↔ ∃ Y, (p : Ainf p R) ^ n • Y = X := fun n X => by
    simp [I, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
  have := isPrecomplete_pi (M := Ainf p R) (ι := Fin d) I
  have : IsPrecomplete I (Matrix (Fin d) (Fin d) (Ainf p R)) := isPrecomplete_pi (ι := Fin d) I
  have := isHausdorff_pi (M := Ainf p R) (ι := Fin d) I
  have : IsHausdorff I (Matrix (Fin d) (Fin d) (Ainf p R)) := isHausdorff_pi (ι := Fin d) I
  let T : H →* AddMonoid.End (Matrix (Fin d) (Fin d) (Ainf p R)) :=
    { toFun g := (AddMonoidHom.mulLeft (u g)).comp (map (tiltGaloisAction₂ p O K g.1)).mapMatrix.toAddMonoidHom
      map_one' := AddMonoidHom.ext fun X => by
        change u 1 * _ = X
        rw [hI 1 (one_mem _), one_mul]
        ext i j n
        exact one_smul (GalK K) ((X i j).coeff n)
      map_mul' g h := AddMonoidHom.ext fun X => by
        change u _ * _ = u g * (map (tiltGaloisAction₂ p O K g.1)).mapMatrix (u h * _)
        rw [hmul, map_mul, mul_assoc]
        congr 2
        ext i j n
        exact mul_smul g.1 h.1 ((X i j).coeff n) }
  have hT : ∀ g X, T g X = u g * X.map (map (tiltGaloisAction₂ p O K g.1)) := fun _ _ => rfl
  refine .imp ?_ <| exists_fixed_of_trace I (fun g : H => map (tiltGaloisAction₂ p O K g.1)) T
    (fun g a v => by simp [hT, Matrix.map_smul']) (fun g => by simp [I, Ideal.mem_span_singleton_self])
    ((inertia O K).subgroupOf H) ?_ 1
    (fun j hj => by simp [hT, hI j hj]) fun g => by simpa [hT] using (mem 1 _).2 (by simpa using h1 g)
  · intro V ⟨hV, h⟩
    refine ⟨?_, h⟩
    obtain ⟨Y, hY⟩ := (mem 1 _).1 (by simpa using hV)
    refine (mkUnit (a := 1) (A := V.det) ?_).isUnit
    have : constantCoeff.mapMatrix V = 1 := by
      rw [← sub_add_cancel V 1, ← hY, map_add, map_one, add_eq_right]
      ext a b : 1
      simp [-constantCoeff_apply]
    rw [← constantCoeff_apply, RingHom.map_det, this, Matrix.det_one, Units.val_one]
  · intro v n hv N hN
    have hfix : ∀ j : H, j.1 ∈ inertia O K → ∀ a b m, tiltGaloisAction₂ p O K j.1 ((v a b).coeff m) = (v a b).coeff m := by
      intro j hj a b m
      simpa [hT, hI j hj] using congrArg (fun X => (X a b).coeff m) (hv j hj)
    have hk : ∀ a b m, (v a b).coeff m ∈ kbar p O K := fun a b m =>
      mem_kbar_of_fixed H hH fun g hg => hfix ⟨g, hg.1⟩ hg.2 a b m
    have hopen : IsOpen (N : Set H) := N.isOpen_of_mem_nhds (g := 1) <| by
      have : ∀ᶠ g : H in nhds 1, ∀ a b, ∀ m : Fin n, g.1 • (v a b).coeff m = (v a b).coeff m := by
        simp only [Filter.eventually_all]
        exact fun a b m => ((continuous_subtype_val.tendsto (1 : H)).eventually
          ((isOpen_stabilizer_kbar ⟨_, hk a b m⟩).mem_nhds (one_mem _))).mono
          fun g hg => congrArg Subtype.val hg
      filter_upwards [this, hc n] with g hg ⟨Y, hY⟩
      choose Z hZ using fun a b => Ideal.mem_span_singleton'.1
        ((mem_span_p_pow_iff_le_coeff_eq_zero (map (tiltGaloisAction₂ p O K g.1) (v a b) - v a b) n).2
          (le_coeff_eq_iff_le_sub_coeff_eq_zero.1 fun m hm => hg a b ⟨m, hm⟩))
      refine (hN g).2 ((mem n _).2 ⟨Y * v.map (map (tiltGaloisAction₂ p O K g.1)) + Matrix.of Z, ?_⟩)
      rw [smul_add, ← Matrix.smul_mul, hY, hT, sub_mul, one_mul]
      ext a b : 1
      simp [hZ, mul_comm _ (Z a b)]
    have := H.quotient_finite_of_isOpen' N hH hopen
    have := Fintype.ofFinite (H ⧸ N)
    exact ⟨this, exists_trace_one hH hopen fun g hg => (hN g).2 (by simp [hv g hg])⟩

end PeriodRingTheory
