import Gln.GaussianModel.SteinbergRankThree.Frobenius.LocalInequality.ConstantWeightLattices

namespace SteinbergRankThree.Frobenius.CalculusWithRadius
open Filter Topology Unif

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {M : Type} [CommMonoid M] [MulDistribMulAction ϖ.group M]
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [PartialOrder C] [IsOrderedAddMonoid C] [IsOrderedModule ℝ C] {H : C} {𝒦 : CalculusWithRadius ϖ M H}
  {J : Subgroup ϖ.group} {T : Multiset ϖ.group} {X Y Z N : M} {r e ε : ℝ}

theorem Near.conjugates {N : ϖ.group → M} (h : 𝒦.Near Z 0 r e) (j : J ≤ ϖ.K) (x : Stable J X) (y : Stable J Y) (l : 𝒦.cls X ≤ 𝒦.cls Y)
    (z : ∀ g ∈ T, g • X * N g = Z) (p : 0 < ε) : ∃ m > 0, ∃ w₀, IsWeight w₀ ∧
      ∀ g ∈ T, ∀ u ∈ J, 𝒦.Near ((g • Y * N g) ^ m) (fun k => w₀ (k * g * u)) ((m : ℕ) * r) (m * (e + ε)) := by
  obtain ⟨P, X', w, c, small, pair, b, t⟩ := h
  obtain ⟨O, o, f⟩ := (𝒦.pair_weight pair).smooth
  let F (g u : ϖ.group) := ((u * g⁻¹) • (P * N g), (u * g⁻¹) • X', fun k => w (k * (u * g⁻¹)))
  have fin : (⋃ g ∈ {g | g ∈ T}, F g '' J).Finite := T.finite_toSet.biUnion fun g _ => by
    refine (Fixes.finite (O := (MulAction.stabilizer _ (P * N g) ⊓ MulAction.stabilizer _ X' ⊓ O).comap (MulAut.conj g).toMonoidHom) (fun u k m => ?_)
      ((((𝒦.isOpen _).inter (𝒦.isOpen _)).inter o).preimage (show Continuous fun k => g * k * g⁻¹ by fun_prop)) isCompact_K).subset (Set.image_mono j)
    obtain ⟨⟨a : (g * k * g⁻¹) • _ = _, b : (g * k * g⁻¹) • _ = _⟩, c : g * k * g⁻¹ ∈ O⟩ := m
    simp only [F, show u * k * g⁻¹ = u * g⁻¹ * (g * k * g⁻¹) by group, mul_smul (u * g⁻¹), a, b, ← mul_assoc _ (u * g⁻¹), f _ _ c]
  have := fin.to_subtype
  have s : ∀ᶠ δ in 𝓝[>] 0, ∀ g ∈ {g | g ∈ T}, δ * ϖ.scale g ≤ ε := T.finite_toSet.eventually_all.2 fun g _ =>
    nhdsWithin_le_nhds (((continuous_mul_const _).tendsto' 0 0 (by simp)).eventually_le_const p)
  obtain ⟨𝒵, few, big⟩ := 𝒦.radius.eventually_enters X' p
  obtain ⟨δ, d : 0 < δ, s, big⟩ := (eventually_mem_nhdsWithin.and (s.and big)).exists
  have tr := 𝒦.transport (ι := ⋃ g ∈ {g | g ∈ T}, F g '' J) (N := (·.1.1)) (X' := (·.1.2.1)) (w := (·.1.2.2)) l (fun ⟨_, m⟩ => by
    obtain ⟨g, i, u, k, rfl⟩ := Set.mem_iUnion₂.1 m
    have := 𝒦.pair_smul (u * g⁻¹) pair
    rwa [← z g i, mul_left_comm, smul_mul', smul_smul, inv_mul_cancel_right, x u k] at this) d
    (few.biUnion fun Z _ => 𝒦.finite_orbit Z (isCompact_K.mul (T.finite_toSet.isCompact.mul isCompact_K)).inv)
  obtain ⟨m, ⟨Q, w₀, q, weight, tr⟩, m0, big⟩ := (tr.and_eventually ((eventually_gt_atTop 0).and big)).exists
  refine ⟨m, m0, w₀, weight, fun g i u k => ?_⟩
  obtain ⟨Y', w', pair', tr⟩ := tr ⟨_, Set.mem_iUnion₂.2 ⟨g, i, u⁻¹, inv_mem k, rfl⟩⟩
  have cancel (k : ϖ.group) : k * (g * u) * (u⁻¹ * g⁻¹) = k := by group
  have sc : δ * m * ϖ.scale (g * u) ≤ m * ε := by grw [← s g i, map_mul, scale_of_mem (j k)]; exact le_of_eq (by ring)
  refine ⟨(g * u) • Q * P ^ m, (g * u) • Y', fun k => w' (k * (g * u)), m * c, ?_, ?_, fun k n => ?_, fun k n => ?_⟩
  · grw [𝒦.cls_mul, 𝒦.cls_smul, 𝒦.mono _ q, 𝒦.cls_pow, small, map_smul, 𝒦.act_H, smul_smul, smul_smul, ← add_smul]
    exact smul_le_smul_of_nonneg_right (by linarith) 𝒦.H_nonneg
  · convert 𝒦.pair_smul (g * u) pair' using 1
    simp only [F, ← mul_inv_rev, smul_mul', smul_pow', smul_inv_smul, mul_smul g u Y, y u k, mul_pow]; ac_rfl
  · have a := (tr (k * (g * u))).1
    simp only [F, cancel, map_mul _ k, scale_of_mem n, one_mul] at a
    have b := abs_le.1 (b k n); have a := abs_le.1 a
    simp only [Pi.zero_apply, mul_assoc k, abs_le] at b ⊢
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · grw [smul_smul, ← big k (B_le n) ((k * (g * u)) • Y') fun Z z => ?_, ← t k n]
    · exact le_of_eq (by ring)
    simpa only [F, smul_mul', smul_pow', smul_inv_smul, smul_smul _ _ X', cancel] using (tr (k * (g * u))).2 _
      (Set.mem_iUnion₂.2 ⟨Z, z, _, Set.inv_mem_inv.2 (Set.mul_mem_mul (B_le n) (Set.mul_mem_mul i (j ‹u ∈ J›))), rfl⟩)

def Kills (J : Subgroup ϖ.group) (T : Multiset ϖ.group) : Prop := ∀ w, IsWeight w → Fixes J w → ∃ c, ∀ g, op T w g = ϖ.scale g * c

theorem ap_pow (n : ℕ) : ap T (X ^ n) = ap T X ^ n := by simp [ap, Multiset.prod_map_pow]

theorem Attains.step {c : ℕ} (h : 𝒦.Attains (ap T X * N) r) (j : J ≤ ϖ.K) (x : Stable J X) (y : Stable J Y) (l : 𝒦.cls X ≤ 𝒦.cls Y)
    (kills : Kills J T) (card : T.card = c + 1) : 𝒦.Attains (ap T X ^ c * ap T Y * N ^ (c + 1)) ((c + 1) * r) := fun ε e => by
  classical
  obtain ⟨n, n0, h⟩ := h (ε / 2 / (c + 1)) (by positivity)
  obtain ⟨m, m0, w, weight, h⟩ := h.conjugates (T := T) (ε := n * ε / 2 / (c + 1)) (N := fun g => (ap (T.erase g) X * N) ^ n) j (x.pow n) (y.pow n) (by simp only [𝒦.cls_pow]; gcongr)
    (fun g i => by rw [smul_pow', ← mul_pow, ← mul_assoc, ← ap_cons, Multiset.cons_erase i]) (by positivity)
  obtain ⟨O, o, f⟩ := weight.smooth
  obtain ⟨R, lists⟩ := exists_lists j o
  obtain ⟨a, const⟩ := kills _ (weight.op _) (lists.fixes f)
  have h := (Near.prod fun g i => Near.prod fun u k => h g i u (lists.mem u k)).of_const fun k i =>
    (const k).trans (Eq.trans (by simp [scale_of_mem i]) (const 1).symm)
  have rest (T : Multiset ϖ.group) : (T.map fun g => ap (T.erase g) X).prod = ap T X ^ (T.card - 1) := by
    induction T using Multiset.induction with
    | empty => simp
    | cons a T ih =>
      rw [Multiset.map_cons, Multiset.map_congr rfl fun g (i : g ∈ T) => by rw [Multiset.erase_cons_tail_of_mem i, ap_cons]]
      obtain rfl | z := eq_or_ne T 0
      · simp
      obtain ⟨c, e⟩ := Nat.exists_eq_add_one.2 (Multiset.card_pos.2 z)
      simp [Multiset.prod_map_mul, ih, e, mul_pow, pow_succ]; ac_rfl
  refine ⟨n * m * (R.card + 1), by positivity, ?_⟩
  convert h using 1
  · simp only [Multiset.map_const', Multiset.prod_replicate, Multiset.prod_map_pow, Multiset.prod_map_mul, rest, card, pow_mul, Multiset.card_cons]
    rw [← ap, ap_pow, ← mul_pow, mul_left_comm, mul_assoc]; rfl
  all_goals simp only [card, Multiset.card_cons]; push_cast; field_simp
  norm_num

theorem le_of_kills (j : J ≤ ϖ.K) (x : Stable J X) (y : Stable J Y) (l : 𝒦.cls X ≤ 𝒦.cls Y) (kills : Kills J T) : 𝒦.AttainsLE (ap T X) (ap T Y) := by
  obtain rfl | z := eq_or_ne T 0
  · exact .refl _
  obtain ⟨c, card⟩ := Nat.exists_eq_add_one.2 (Multiset.card_pos.2 z)
  intro N r h
  have k (n : ℕ) : ∃ b, b + c ^ n = (c + 1) ^ n ∧ 𝒦.Attains (ap T (X ^ c ^ n) * (ap T Y ^ b * N ^ (c + 1) ^ n)) ((c + 1) ^ n * r) := by
    induction n with
    | zero => exact ⟨0, rfl, by simpa⟩
    | succ n ih =>
      obtain ⟨b, e, h⟩ := ih
      refine ⟨c ^ n + b * (c + 1), by rw [pow_succ (c + 1), ← e]; ring, ?_⟩
      convert h.step j (x.pow _) (y.pow (c ^ n)) (by simp only [𝒦.cls_pow]; gcongr) kills card using 1
      · simp only [ap_pow, pow_succ _ n, pow_mul, pow_add _ (c ^ n), mul_pow, mul_assoc]
      · ring
  refine .of_small (ap T X) fun ε e => ?_
  obtain ⟨n, s⟩ := exists_pow_lt_of_lt_one e ((div_lt_one c.cast_add_one_pos).2 (lt_add_one (c : ℝ)))
  obtain ⟨b, e, h⟩ := k n
  rw [div_pow, div_lt_iff₀' (by positivity)] at s
  refine ⟨(c + 1) ^ n, by positivity, c ^ n, by simpa using s.le, ?_⟩
  convert h.mul_right (ap T Y ^ c ^ n) using 1
  · rw [mul_pow, ap_pow, ← e, pow_add (ap T Y)]; ac_rfl
  · simp

theorem smul_le_of_kills (j : J ≤ ϖ.K) (x : Stable J X) (y : Stable J Y) (l : 𝒦.cls X ≤ 𝒦.cls Y) (kills : Kills J T) (g : ϖ.group) :
    𝒦.AttainsLE (g • ap T X) (g • ap T Y) := by
  have := le_of_kills (T := T.map (g * ·)) j x y l fun w a b => by
    obtain ⟨c, h⟩ := kills w a b
    exact ⟨ϖ.scale g * c, fun k => by simpa [op, mul_assoc] using h (k * g)⟩
  simpa [ap, Multiset.smul_prod', mul_smul] using this

end SteinbergRankThree.Frobenius.CalculusWithRadius
