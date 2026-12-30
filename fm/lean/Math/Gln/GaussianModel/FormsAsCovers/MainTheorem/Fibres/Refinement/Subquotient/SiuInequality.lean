import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.SiuInequality

namespace FormsAsCovers.Summit.Model
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Finset Tests.Sec

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {A B : P → ℝ}

theorem exists_common_denominator {K E : Type} [OpField K] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] (X : Variety K E d) {A B x} (h : IsParams X B x) (a : IsPolytope A)
    (b : IsPolytope B) (lt : X.vol (A + B) < X.vol A + X.vol A) : ∃ σ, IsUnit σ ∧ ∀ i, (x i).1 * σ ∈ X.𝒜 A := by
  obtain ⟨φ, le⟩ : ∃ φ, ∀ G : Val E, G φ ≤ B G := let ⟨s, ⟨φ, m⟩, e⟩ := b; ⟨φ, fun G => e ▸ le_sup' G m⟩
  let N (n : ℕ) := X.Γ (A + n • B)
  have up {z : Cen X} (m : z.1 ∈ X.𝒜 B) : Raises N z := fun n v k => X.Γ_mono (le_of_eq (by module)) (map_le_Γ m _ ⟨v, k, rfl⟩)
  have zero (z : Cen X) : Raises (⊥ : ℕ → Submodule (Values K)ᵐᵒᵖ X.Amb) z := fun _ v (k : v = 0) => by simp [k]
  let I := enlarge N ⊥ (cenUnit X φ)
  have keep (i) : Raises I (x i) := (up (h.mem i)).enlarge (zero _)
  have inj : Function.Injective (X.act (X.unit φ)) := (AddChar.val_isUnit ..).smul_bijective.1
  have exact := (h.exact a).enlarge (f := cenUnit X φ) (up <| h.mem ·) (zero <| x ·) (up (X.unit_mem le)) (zero _) fun _ _ v _ k => inj (Eq.trans k (map_zero _).symm)
  have swap {v j} (i) (o : x j • v ∈ tors I (x j) 1) : x i • v ∈ tors I (x j) 1 := (Filter.map_add_atTop_eq_nat 1).ge <|
    Eventually.mono (f := atTop) o fun n (k : x j ^ n • x j • v ∈ I (1 + n)) => show x j ^ (n + 1) • x i • v ∈ I (1 + n + 1) by rw [smul_comm, pow_succ, mul_smul]; exact keep i k
  have key (s : Finset (Fin (d + 1))) : Rk (N 0) (s.inf fun i => (tors I (x i) 1).comap (X.act (x i))) ≤ Rk (N 1) (s.inf fun i => tors I (x i) 1) := by
    have split (U V W : Submodule (Values K)ᵐᵒᵖ X.Amb) : Rk U (W ⊓ V) = Rk U V + Rk (U ⊓ V) W := by
      rw [← Rk.self_inf, inf_comm W, ← inf_assoc, ← Rk.add_of_le (inf_le_left : U ⊓ V ≤ U) inf_le_left, Rk.self_inf, Rk.self_inf]
    induction s using Finset.cons_induction with
    | empty => exact (Rk.eq_zero le_top).trans_le zero_le
    | cons i s _ ih =>
      rw [inf_cons, inf_cons, split, split, ← Rk.map_left]
      refine add_le_add ih (Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun v m => ⟨up (h.mem i) m.1,
        Submodule.mem_finsetInf.2 fun j k => swap i (Submodule.mem_finsetInf.1 m.2 j k)⟩))
  obtain ⟨ξ, ⟨m, k⟩, ne⟩ : ∃ ξ ∈ N 0 ⊓ univ.inf fun i => (tors I (x i) 1).comap (X.act (x i)), ξ ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot fun z => lt.not_ge <| by
    have p (D) : 0 ≤ X.vol D := ENNReal.toReal_nonneg
    have sub : (N 0).map (X.act (X.unit φ)) ≤ N 1 := Submodule.map_le_iff_le_comap.2 fun _ m => up (z := cenUnit X φ) (X.unit_mem le) m
    replace key := (key univ).trans (Rk.anti_right (show (N 0).map (X.act (X.unit φ)) ≤ _ from Finset.le_inf fun i _ v ⟨w, m, e⟩ =>
      Eventually.of_forall (Nat.rec (mem_enlarge.2 ⟨w, m, by rw [pow_zero, one_smul]; exact sub_eq_zero.2 e.symm⟩) fun n k => by rw [pow_succ', mul_smul]; exact keep i k)))
    rw [← Rk.self_inf, z] at key
    replace key := (add_le_add_left key _).trans_eq (Rk.add_of_le sub bot_le)
    rw [Rk.map_left, Submodule.comap_bot, LinearMap.ker_eq_bot.2 inj] at key
    rwa [X.Rk_Γ, X.Rk_Γ, zero_nsmul, add_zero, one_nsmul, ← ENNReal.ofReal_add (p _) (p _), ENNReal.ofReal_le_ofReal_iff (p _)] at key
  have this (i) := mem_enlarge.1 <| exact.mem (a := 1) (up <| h.mem ·) keep le_rfl (up (h.mem i) m) fun j => swap i (Submodule.mem_finsetInf.1 k j (mem_univ _))
  choose w mem eq using this
  have low {v} (m : v ∈ N 0) : v ∈ X.Γ A := by simpa [N] using m
  obtain ⟨t, m, e, unit⟩ := X.exists_isUnit (ι := Option _) (g := fun i => (·.elim (x i).1 (Pi.single i (-X.unit φ)))) (p := (·.elim 1 0)) (D := fun _ => A) (ξ := (·.elim ξ w))
    (by rintro i (_ | j) s; exacts [(Subring.mem_center_iff.1 (x i).2 s).symm, by obtain rfl | n := eq_or_ne j i <;> simp [*, X.commute_unit]])
    (by simp [Option.forall]) (Option.forall.2 ⟨low m, (low <| mem ·)⟩) (fun i => by simpa [Pi.single_apply, sub_eq_add_neg] using! eq i) (by simpa)
  refine ⟨X.unit (-φ) * t none, (AddChar.val_isUnit ..).mul (by simpa using unit), fun i => ?_⟩
  rw [← (X.commute_unit ..).left_comm, show (x i).1 * t none = X.unit φ * t (some i) by simpa [Pi.single_apply, add_neg_eq_zero] using e i, ← mul_assoc,
    ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
  exact m _

theorem Effective.of_double (a : IsConvex A) (b : IsConvex B) (h : X.vol (A + B) < X.vol A + X.vol A) : X.Effective (A - B) := fun Y => by
  obtain ⟨⟨x, chart, -⟩, N, n⟩ := And.intro (Y.all.params b) (X.exists_near a)
  suffices ∃ t, IsUnit t ∧ ∀ i, (x i).1 * t ∈ Y.all.sec A from this.imp fun t => .imp_right fun k => ⟨B, A, b, a, by simp, fun _ => Over.mul_mem_of_chart chart b k a (add_comm ..).le⟩
  obtain ⟨(L : ∀ k, Val (X.E k) → ℝ), y, l, params, rfl⟩ := chart
  have (k : ℕ) : ∃ σ : (Y.variety k).Lim, IsUnit σ ∧ ((Y.variety k).vol (N k + L k) < (Y.variety k).vol (N k) + (Y.variety k).vol (N k) →
      ∀ i, (y k i).1 * σ ∈ (Y.variety k).𝒜 (N k)) := (em _).elim (fun lt => (exists_common_denominator _ (params k) (n.2 k) (Near.polytope l k) lt).imp fun _ h => ⟨h.1, fun _ => h.2⟩)
    fun lt => ⟨1, isUnit_one, (absurd · lt)⟩
  choose t unit late using this
  refine ⟨t, Pi.isUnit_iff.2 unit, fun i => (Tests.Tower.mem_sec (T := Y.tower) n).2 fun _ R _ => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(Y.tower.tendsto (n.add l)).eventually_lt ((Y.tower.tendsto n).add (Y.tower.tendsto n)) h] with k lt
  exact (Rk.eq_zero (map_le_Γ (late k lt i) _)).symm

end FormsAsCovers.Summit.Model
