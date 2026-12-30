import Gln.Motives.AbelianVarieties.Shtukas.Chart.Ramp
open scoped FiniteCoverTheory.Flags

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Theta.UpperProof
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags QuotientAddGroup

variable {ι V : Type} [AddCommGroup V] {A D : AddSubgroup V} {a a' : ι → ℕ} {x : V × (ι → V)} {ℓ n : ℕ}

variable (ι) in
def big (A : AddSubgroup V) : AddSubgroup (V × (ι → V)) := A.prod (.pi .univ fun _ => A)

theorem mem_big : x ∈ big ι A ↔ x.1 ∈ A ∧ ∀ k, x.2 k ∈ A := by simp [big, AddSubgroup.mem_prod, AddSubgroup.mem_pi]

theorem big_mono : Monotone (big ι (V := V)) := fun _ _ h _ k =>
  mem_big.2 ⟨h (mem_big.1 k).1, fun j => h ((mem_big.1 k).2 j)⟩

variable (V) in
def sh (a : ι → ℕ) : V × (ι → V) ≃+ V × (ι → V) where
  toFun x := (x.1, x.2 + fun k => a k • x.1)
  invFun x := (x.1, x.2 - fun k => a k • x.1)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by ext <;> simp; abel

def line (D : AddSubgroup V) (a : ι → ℕ) : AddSubgroup (V × (ι → V)) :=
  ((⊤ : AddSubgroup V).prod (.pi .univ fun _ => D)).map (sh V a).toAddMonoidHom

theorem mem_line : x ∈ line D a ↔ ∀ k, x.2 k - a k • x.1 ∈ D := by
  rw [line, AddSubgroup.mem_map_equiv]; simp [AddSubgroup.mem_prod, AddSubgroup.mem_pi, sh]

theorem map_big : (big ι D).map (sh V a).toAddMonoidHom = big ι D := by
  ext x
  rw [AddSubgroup.mem_map_equiv, mem_big, mem_big]
  refine and_congr_right fun h => forall_congr' fun k => ?_
  change x.2 k - a k • x.1 ∈ D ↔ _
  rw [sub_eq_add_neg]; exact add_mem_cancel_right (neg_mem (nsmul_mem h _))

theorem big_le_line : big ι D ≤ line D a := fun _ h =>
  mem_line.2 fun k => sub_mem ((mem_big.1 h).2 k) (nsmul_mem (mem_big.1 h).1 _)

variable (V) in
def mul (N : ℕ) : AddSubgroup V := (N • AddMonoidHom.id V).range

theorem mem_mul {N : ℕ} {x : V} : x ∈ mul V N ↔ ∃ y, N • y = x := Iff.rfl

theorem mul_anti (L : ℕ) : Antitone fun i => mul V (L ^ i) := fun i j h _ k => by
  obtain ⟨y, rfl⟩ := mem_mul.1 k
  exact mem_mul.2 ⟨L ^ (j - i) • y, by rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]⟩

def chain (ℓ : ℕ) (D : AddSubgroup V) (i : ℕ) : AddSubgroup V := mul V (ℓ ^ i) ⊔ D

theorem chain_anti : Antitone (chain ℓ D) := fun _ _ h => sup_le_sup_right (mul_anti ℓ h) _

theorem chain_zero (x : V) : x ∈ chain ℓ D 0 := AddSubgroup.mem_sup_left (mem_mul.2 ⟨x, by simp⟩)

theorem chain_last (kill : ∀ x : V, ℓ ^ n • x = 0) : chain ℓ D n = D :=
  sup_of_le_right fun x h => by obtain ⟨y, rfl⟩ := mem_mul.1 h; simp [kill]

theorem chain_succ {i : ℕ} {x : V} (h : x ∈ chain ℓ D i) : ℓ • x ∈ chain ℓ D (i + 1) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 h
  obtain ⟨y, rfl⟩ := mem_mul.1 hy
  exact AddSubgroup.mem_sup.2 ⟨_, mem_mul.2 ⟨y, rfl⟩, _, nsmul_mem hz ℓ, by rw [nsmul_add, pow_succ', mul_smul]⟩

theorem line_graded (h : ∀ k, (a k : ZMod ℓ) = a' k) (i : ℕ) :
    big ι (chain ℓ D (i + 1)) ⊔ big ι (chain ℓ D i) ⊓ line D a ≤ big ι (chain ℓ D (i + 1)) ⊔ big ι (chain ℓ D i) ⊓ line D a' := by
  refine sup_le le_sup_left fun x ⟨p, q⟩ => ?_
  have p := mem_big.1 p
  have d (k) : a k • x.1 - a' k • x.1 ∈ chain ℓ D (i + 1) := by
    obtain ⟨c, e⟩ := ((ZMod.natCast_eq_natCast_iff ..).1 (h k).symm).dvd
    rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul, e, mul_comm, mul_smul, natCast_zsmul]
    exact zsmul_mem (chain_succ p.1) c
  refine AddSubgroup.mem_sup.2 ⟨(0, fun k => a k • x.1 - a' k • x.1), mem_big.2 ⟨zero_mem _, d⟩,
    (x.1, fun k => x.2 k - (a k • x.1 - a' k • x.1)), ⟨mem_big.2 ⟨p.1, fun k => sub_mem (p.2 k) (chain_anti i.le_succ (d k))⟩,
      mem_line.2 fun k => ?_⟩, by ext <;> simp⟩
  convert mem_line.1 q k using 1
  dsimp only; abel

theorem exists_coords [Fintype ι] [Finite V] [p : Fact ℓ.Prime] (kill : ∀ x : V, ℓ ^ n • x = 0) {a : Option ι → ι → ℕ}
    (ind : AffineIndependent (ZMod ℓ) fun j k => (a j k : ZMod ℓ)) :
    ∃ Φ : V × (ι → V) ≃+ (Option ι → V), (∀ A x, x ∈ big ι A ↔ ∀ j, Φ x j ∈ A) ∧
      ∀ D j x, x ∈ line D (a j) ↔ ∀ j' ≠ j, Φ x j' ∈ D := by
  classical
  let Ψ : (Option ι → V) →+ V × (ι → V) :=
    .mk' (fun x => (∑ j, x j, fun k => ∑ j, a j k • x j)) fun _ _ => by ext <;> simp [-Fintype.sum_option, Finset.sum_add_distrib]
  let M : Matrix (Option ι) (Option ι) ℤ := .of fun k j => k.elim 1 fun k => a j k
  have det : ¬ (ℓ : ℤ) ∣ M.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_det, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨w, ne, e⟩
    refine ne (funext fun j => affineIndependent_iff.1 ind .univ w ?_ (funext fun k => ?_) j (by simp))
    · simpa [-Fintype.sum_option, M, Matrix.mulVec, dotProduct] using congrFun e none
    · simpa [-Fintype.sum_option, M, Matrix.mulVec, dotProduct, mul_comm] using congrFun e (some k)
  obtain ⟨u, v, uv⟩ : IsCoprime ((ℓ : ℤ) ^ n) M.det :=
    ((Nat.prime_iff_prime_int.1 p.out).coprime_iff_not_dvd.2 det).pow_left
  have mem (A : AddSubgroup V) (x) : Ψ x ∈ big ι A ↔ ∀ j, x j ∈ A := by
    rw [mem_big]
    refine ⟨fun h j => ?_, fun h => ⟨sum_mem fun j _ => h j, fun k => sum_mem fun j _ => nsmul_mem (h j) _⟩⟩
    have r (k) : ∑ j, M k j • x j ∈ A := by
      cases k with
      | none => simpa [-Fintype.sum_option, M, Ψ] using h.1
      | some k => simpa [-Fintype.sum_option, M, Ψ] using h.2 k
    have e : ∑ k, M.adjugate j k • ∑ j, M k j • x j = M.det • x j := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul]
      simp [-Fintype.sum_option, -zsmul_eq_mul, Matrix.one_apply]
    rw [← one_smul ℤ (x j), ← uv, add_smul, mul_smul, mul_smul, ← Nat.cast_pow, natCast_zsmul, kill, ← e, smul_zero, zero_add]
    exact zsmul_mem (sum_mem fun k _ => zsmul_mem (r k) _) _
  have inj : Function.Injective Ψ := (injective_iff_map_eq_zero _).2 fun x h => funext ((mem ⊥ x).1 (h ▸ zero_mem _))
  let e := AddEquiv.ofBijective Ψ (inj.bijective_of_nat_card_le (Nat.card_congr (Equiv.piOptionEquivProd (β := fun _ => V))).ge)
  have mem' (A : AddSubgroup V) (x) : x ∈ big ι A ↔ ∀ j, e.symm x j ∈ A := by
    rw [← mem]; exact iff_of_eq (congrArg _ (e.apply_symm_apply x).symm)
  refine ⟨e.symm, mem', fun D j x => ?_⟩
  have single (y : V) : e.symm (y, fun k => a j k • y) = Pi.single j y :=
    e.symm_apply_eq.2 (by ext <;> simp [-Fintype.sum_option, e, Ψ, Pi.single_apply])
  constructor
  · intro h j' ne
    have := (mem' D (x - (x.1, fun k => a j k • x.1))).1 (mem_big.2 ⟨by simp, mem_line.1 h⟩) j'
    simpa [single, ne] using this
  · intro h
    rw [← sub_add_cancel x (e.symm x j, fun k => a j k • e.symm x j)]
    refine add_mem (big_le_line ((mem' _ _).2 fun j' => ?_)) (mem_line.2 (by simp))
    by_cases ne : j' = j
    · simp [single, ne]
    · simp [single, ne, h j' ne]

theorem two_stages {L : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (Λ x a Q : GaussianFoundations.Flag L) {κ : ℝ} (pos : 0 < κ) (le : ‖x‖ ≤ κ) :
    dist (((1 + κ⁻¹ : ℝ) • (((κ : ℝ) • Λ) + x)) + a) ((((κ : ℝ) • Λ) + x) + Q) ≤ 1 + dist (Λ + a) Q := by
  have i := (inv_pos.2 pos).le
  rw [GaussianFoundations.Flag.add_smul _ zero_le_one i, (rotates_dil _ a 1 κ⁻¹).assoc, GaussianFoundations.Flag.one_smul]
  refine (dist_coneAdd_le₂ _ _ _ _).trans ?_
  rw [dist_self, zero_add]
  refine (dist_triangle _ (Λ + a) _).trans (add_le_add ((dist_coneAdd_le₂ _ _ _ _).trans ?_) le_rfl)
  rw [dist_self, add_zero, flag_smul_add, inv_dil_dil pos, dist_add_left_eq_norm, GaussianFoundations.Flag.norm_smul _ i]
  exact inv_mul_le_one_of_le₀ le pos.le

variable [Fintype ι] [Finite V] {S T : System}

theorem stage (f : S.Hom T) (y : T.Flag V) :
    dist (T.quot (big ι D) + T.move (sh V a).toEquiv (T.oplus y 0)) (T.quot (line D a)) ≤ ‖y + T.quot D‖ := by
  set K : AddSubgroup (ι → V) := .pi .univ fun _ => D
  have zero (u : T.Flag V) : GaussianFoundations.Flag.pair (T.oplus u 0) (T.oplus 0 (T.quot K)) = 0 := by
    rw [← T.pair_move (.prodComm _ _), T.oplus_comm, T.oplus_comm, GaussianFoundations.Flag.pair_comm, pair_of_indep (T.total_eq _)]
    · simp
    intro s t
    rw [← f.flag_quot, T.cut_oplus_zero, T.cut_zero_oplus, f.cut_flag]
    exact (f.indep _ _).trans (congrArg₂ _ (((T.embed_inl (ι → V) V).scales.rk_eq _).trans ((one_mul _).trans (f.len_sub _))).symm
      (((T.embed_inr (ι → V) V).scales.rk_eq _).trans (one_mul _)).symm)
  have sum : (T.oplus y (0 : T.Flag (ι → V)) + T.oplus (T.quot D) 0) = T.oplus (y + T.quot D) 0 := by
    simp only [T.oplus_zero]
    exact ((T.embed_inl V (ι → V)).map_add _ _).symm
  have rot : Rotates (T.oplus y 0) (T.oplus (T.quot D) 0) (T.oplus 0 (T.quot K)) := by
    rw [Rotates, sum, zero, zero, zero, add_zero]
  rw [← map_big (a := a), line, big, ← T.move_quot, ← T.move_quot, ← T.oplus_quot, ← T.oplus_quot,
    ← T.move_add₃, T.dist_move, T.quot_top, FiniteCoverTheory.Flags.coneAdd_comm₂, T.oplus_eq_add₂ (T.quot _), ← rot.assoc, sum, ← T.oplus_eq_add₂]
  exact (T.dist_oplus_le _ _ _ _).trans (by rw [dist_self, add_zero]; exact (FiniteCoverTheory.Flags.norm_eq_dist _).ge)

theorem exists_rampFunction_chart [Fact ℓ.Prime] (S : System) (D : AddSubgroup V) (kill : ∀ x : V, ℓ ^ n • x = 0) {m : Option ι → ι → ZMod ℓ}
    (ind : AffineIndependent (ZMod ℓ) m) :
    ∃ (κ : Type) (_ : Fintype κ) (q : κ → Setoid (V × (ι → V))) (ρ : κ → ℝ) (c : Option ι → κ → ℝ), IsChart q ∧
      S.quot (big ι D) = S.chart q (-∑ j, c j) ∧ (∀ j, ‖S.chart q (c j)‖ ^ 2 ≤ ‖S.quot (big ι D)‖ ^ 2) ∧
      ∀ (T : System) (_ : S.Hom T) (j) (a : ι → ℕ) (y : T.Flag V), (∀ k, a k = m j k) →
        dist (T.chart q ρ + T.move (sh V a).toEquiv (T.oplus y 0) : GaussianFoundations.Flag _) (T.chart q ρ + T.chart q (c j) : GaussianFoundations.Flag _) ≤
          ‖((y + T.quot D : GaussianFoundations.Flag _) : GaussianFoundations.Flag _)‖ + 2 := by
  classical
  obtain ⟨Φ, hΦ, hl⟩ := exists_coords kill (a := fun j k => (m j k).val) (by simpa using ind)
  obtain ⟨κ, _, r, hr, hs⟩ := exists_chart_of_chains (chain_anti (ℓ := ℓ) (D := D)).isChain_range IsChain.empty
  choose s hs using fun i => hs _ (.inl ⟨i, rfl⟩)
  have rel (i x y) : -x + y ∈ chain ℓ D i ↔ ∀ k ∈ s i, r k x y := by rw [← leftRel_apply, hs]; rfl
  let q (k : Option ι × κ) : Setoid (V × (ι → V)) := (r k.2).comap fun x => Φ x k.1
  have hq : IsChart q := by
    obtain ⟨a, b⟩ := isChart_iff.1 hr
    refine isChart_iff.2 ⟨fun x y h => Φ.injective (funext fun j => a _ _ fun k => h (j, k)), fun x => ?_⟩
    choose z hz using fun j => b fun k => Φ (x (j, k)) j
    exact ⟨Φ.symm z, fun k => by simpa [q, Setoid.comap_rel] using hz k.1 k.2⟩
  have hD (T : System) (i) : T.quot (big ι (chain ℓ D i)) = T.chart q (Set.indicator {k | k.2 ∈ s i} 1) := by
    rw [← T.read_joint hq, Spaces.quot]
    congr 1; ext x y
    rw [leftRel_apply, hΦ]; simp [rel, q, Setoid.comap_rel]
  have hB (T : System) (j) : T.quot (line D fun k => (m j k).val) = T.chart q (Set.indicator {k | k.1 ≠ j ∧ k.2 ∈ s n} 1) := by
    rw [← T.read_joint hq, Spaces.quot]
    congr 1; ext x y
    rw [leftRel_apply, hl, ← chain_last (D := D) kill]; simp [rel, q, Setoid.comap_rel]; grind
  have hΛ (T : System) := hD T n
  rw [chain_last kill] at hΛ
  set E := fun i => big ι (chain ℓ D i)
  have anti : Antitone E := big_mono.comp_antitone chain_anti
  obtain ⟨ρ, hρ⟩ := System.OnChain.onChain_quotientFlagSum (S := S) (A := .range E) (D := E) (m := n + 1) (fun i _ => ⟨i, rfl⟩) _ q hq
    (by rintro _ ⟨i, rfl⟩; exact ⟨_, (hD S i).symm⟩)
  set K := ‖S.quotientFlagSum E (n + 1)‖ + 1
  have pos : 0 < K := add_pos_of_nonneg_of_pos (GaussianFoundations.Flag.norm_nonneg _) one_pos
  refine ⟨_, inferInstance, q, (1 + K⁻¹) • (K • Set.indicator {k | k.2 ∈ s n} 1 + ρ),
    fun j k => if k.1 = j ∧ k.2 ∈ s n then -1 else 0, hq, ?_, fun j => ?_, fun T f j a y ha => ?_⟩
  · rw [hΛ]; congr 1; ext k
    by_cases h : k.2 ∈ s n <;> simp [-Fintype.sum_option, h]
  · rw [hΛ, S.size_chart_sq hq, S.size_chart_sq hq]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (ent_nonneg _)
    by_cases h : k.2 ∈ s n <;> by_cases h' : k.1 = j <;> simp [h, h']
  have le : ‖(T.quotientFlagSum E (n + 1) : GaussianFoundations.Flag _)‖ ≤ K := by rw [← f.flag_ramp_of_antitone anti, f.size_flag]; simp [K]
  rw [← T.dil_chart hq _ (by positivity), ← T.chart_add_chart₂ hq, ← T.dil_chart hq _ pos.le, ← hΛ, ← f.flag_chart hq ρ, hρ,
    f.flag_ramp_of_antitone anti]
  have one := two_stages (T.quot (big ι D)) _ (T.move (sh V a).toEquiv (T.oplus y 0)) (T.quot (line D a)) pos le
  have two := two_stages (T.quot (big ι D)) _ (T.chart q fun k => if k.1 = j ∧ k.2 ∈ s n then -1 else 0)
    (T.quot (line D fun k => (m j k).val)) pos le
  have top (B : AddSubgroup (V × (ι → V))) : E 0 ⊔ B = E 0 :=
    sup_of_le_left fun _ _ => mem_big.2 ⟨chain_zero _, fun _ => chain_zero _⟩
  have last : E n = big ι D := congrArg (big ι) (chain_last kill)
  rw [T.add_ramp_add_quot_congr (A := .range E) (B := line D a) (B' := line D fun k => (m j k).val) anti.isChain_range
    ((System.OnChain.quot (S := T) (show big ι D ∈ Set.range E from ⟨n, last⟩)).smul K) (fun i _ => ⟨i, rfl⟩) anti (by rw [top, top])
    (by rw [last, inf_of_le_left big_le_line, inf_of_le_left big_le_line])
    fun i _ => (line_graded (by simp [ha]) i).antisymm (line_graded (by simp [ha]) i)] at one
  have zero : (T.quot (big ι D) + (T.chart q fun k => if k.1 = j ∧ k.2 ∈ s n then -1 else 0) : GaussianFoundations.Flag _) =
      T.quot (line D fun k => (m j k).val) := by
    rw [hΛ, hB, T.chart_add_chart₂ hq]; congr 1; ext k
    by_cases h : k.2 ∈ s n <;> by_cases h' : k.1 = j <;> simp [h, h']
  rw [zero, dist_self] at two
  exact (dist_triangle_right _ _ _).trans ((add_le_add one two).trans (by linarith [stage (D := D) (a := a) f y]))

end ShtukaTheory.Theta.UpperProof
