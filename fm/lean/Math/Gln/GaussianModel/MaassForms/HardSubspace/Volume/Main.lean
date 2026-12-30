import Gln.GaussianModel.MaassForms.HardSubspace.WordCount
import Gln.GaussianModel.MaassForms.HardSubspace.Volume.ExtremalVolume
import Gln.GaussianModel.MaassForms.HardSubspace.Volume.Halving
import Gln.GaussianModel.MaassForms.HardSubspace.Volume.Restriction

noncomputable section
namespace Maass.HardSubspace₂.Volume
open Filter Equiv GaussianFoundations.Cost GaussianFoundations.Cube.CubeVolumes Letters
variable {K A B ι κ κ' P : Type} [Field K] [Ring A] [Fintype P] {k N : ℕ}

variable (B ι k) in
def split : Site B ι k ≃ (B × ι) × ({w : Bits k // w ≠ fun _ => false} → B) where
  toFun x := ((x.1 fun _ => false, x.2), fun w => x.1 w)
  invFun p := (fun w => if h : w = fun _ => false then p.1.1 else p.2 ⟨w, h⟩, p.1.2)
  left_inv _ := by ext <;> grind
  right_inv _ := by ext <;> grind

variable (N) in
@[simps] def each (e : ι ≃ κ × κ') : (Fin N → ι) ≃ (Fin N → κ) × (Fin N → κ') where
  toFun x := (fun s => (e (x s)).1, fun s => (e (x s)).2)
  invFun p s := e.symm (p.1 s, p.2 s)
  left_inv _ := by simp
  right_inv _ := by simp

variable (ι) in
abbrev some (E : (Fin N → Bits k → B) ≃ κ × κ') : (Fin N → Site B ι k) ≃ κ × κ' × (Fin N → ι) :=
  (each N (.refl _)).trans ((E.prodCongr (.refl _)).trans (prodAssoc ..))

variable [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem lift_onSite [Fintype κ'] [DecidableEq κ'] (e : ι ≃ κ × κ') (s : Fin N) (g) : lift (each N e) (onSite s g) = onSite s (lift e g) := by
  ext x y
  have (t : Fin N) : x t = y t ↔ (e (x t)).1 = (e (y t)).1 ∧ (e (x t)).2 = (e (y t)).2 := by rw [← Prod.ext_iff, e.injective.eq_iff]
  simp only [lift_apply, onSite, Matrix.of_apply, each_apply, funext_iff, this]; grind

theorem exists_letters {T : Letters (B × ι)} {Z : ℕ} (h : T.mass ≤ Z) (k) : ∃ S : Letters (Site B ι k), S.Spans ∧ S.mass ≤ (2 * (2 * Z) : ℕ) ∧
    (∀ p ∈ T, (lift (split B ι k) p.1, p.2) ∈ S) ∧ ∀ t, (letter B ι k t, t + (Z + 1 + 1)) ∈ S := by
  obtain ⟨S, s, a, b⟩ := exists_spans (mass_union_le ((mass_map (lift (split B ι k)).toMonoidHom T).trans h)
    (weight_seq (letter B ι k) (Z + 1)) Nat.lt_two_pow_self.le)
  exact ⟨S, a, b, fun p m => s (.inl ⟨p, m, rfl⟩), fun t => s (.inr ⟨t, rfl⟩)⟩

variable [Nonempty B] [Nonempty ι] [Nonempty κ] {Φ : Coeffs K A} {v : P → AbsoluteValue K ℝ}

theorem exists_moved {T : Letters (B × ι)} {S : Letters (Site B ι k)} {l : ℕ} {q c : ℝ} (hT : T.Spans) (hS : S.Spans)
    (old : ∀ p ∈ T, (lift (split B ι k) p.1, p.2) ∈ S) (new : ∀ t, (letter B ι k t, t + l) ∈ S) (hq : 0 ≤ q) (c0 : 0 < c) (c1 : c ≤ 1)
    (X : MatrixWeightDataCost Φ (S.power N) q v) {E : (Fin N → Bits k → B) ≃ κ × κ'} (dear : (1 + c) * Fintype.card κ ≤ X.cost (merge A (some ι E) 0)) :
    ∃ d, Moved Φ (T.power N) v q (d ^ 2) ∧ c / 3 ≤ 2 * (√2 ^ k * (2 * d + q * √N * (16 * l + 40))) := by
  obtain ⟨r, ⟨h, le⟩, eq⟩ := exists_isRank X.weightCondition₅Cost (orders (bounded_zero Φ) one_pos hq (hS.power N))
    (cost_one_le_constant X (dear.trans_lt' (by positivity))) (merge A (some ι E) 0)
  let e := each N (split B ι k)
  have H : ∀ p ∈ T.power N, (lift e p.1, p.2) ∈ S.power N := fun p ⟨s, g, m, u⟩ => ⟨s, _, old (g, p.2) m, u ▸ lift_onSite ..⟩
  refine ⟨len r (exchange e), ⟨restrictMatrixWeightDataCost H X, restrict e r, ⟨isRank_restrict (left_le e) (right_le H) h
    (orders (bounded_zero Φ) one_pos hq (hT.power N)), fun _ _ _ _ _ => le _ _ _ _ _⟩, ?_⟩, ?_⟩
  · simp only [(rank h).len_exchange, gap, ← merge_eq, restrict, widen_merge, le_rfl]
  have top : len r (exchange (some ι E)) ≤ 2 * len r (blocks B ι N (low (k := k) k)) :=
    (rank h).len_le_twice (each N (.refl _)).symm (each N (.refl _)).symm (by simp [blocks, low, funext_iff])
      fun x b => ⟨(E b).1, E.symm (x, (E b).2), by simp [-each_apply]⟩
  have z (w : Bits k) : low 0 w ↔ w = fun _ => false := by simp [low, funext_iff]
  have bot : len r (blocks B ι N (low (k := k) 0)) ≤ 2 * len r (exchange e) :=
    (rank h).len_le_twice e.symm (whole _).symm (by simp) fun x b =>
      ⟨fun s => (fun w => if low 0 w then (b s).1 else (x s).1 w, (x s).2), fun s => ((x s).1 fun _ => false, (b s).2), fun j => by
        ext <;> simp [blocks, e, split, z] <;> grind⟩
  grw [(rank h).le_len c0 c1 (dear.trans eq.ge), top, len_blocks (rank h) hq fun t s => letter_mem ⟨s, _, new t, rfl⟩, bot]

instance hasVolumes [HasCostBitMergeColengthBound] : HasVolumes := by
  obtain ⟨c', p, H⟩ := HasCostBitMergeColengthBound.out
  obtain ⟨c, c0, c1, le⟩ : ∃ c > 0, c ≤ 1 ∧ c ≤ c' := ⟨min 1 c', by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨c ^ 3 / 1152, by positivity, fun Z => ?_⟩
  set L : ℝ := 16 * (Z + 1 + 1 : ℕ) + 40 with hL
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop (pow_pos c0 3)).eventually_ge_atTop (288 * L ^ 2)] with j hj
  intro K A P ι _ _ _ _ _ _ _ Φ v T hv mass hT N hN
  refine volumes_of_moved hv (hT.power N) fun η hη => ?_
  obtain ⟨n, ⟨q, hq, small, H⟩, big, long⟩ := ((H ((2 * (2 * Z)) ^ N)).and_eventually
    (((tendsto_natCast_atTop_atTop.const_mul_atTop (r := c * η ^ 2) (by positivity)).eventually_gt_atTop 1).and (eventually_ge_atTop (2 ^ j * N)))).exists
  replace small : c * q ^ 2 * n ≤ 1 := by grw [le, small]
  refine ⟨q, hq, le_of_not_gt fun l => big.not_ge (by grw [l, small]), ?_⟩
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near (x := (n / (2 ^ j * N) : ℝ)) ((one_le_div (by positivity)).2 (mod_cast long)) one_lt_two
  rw [le_div_iff₀ (by positivity)] at lo; rw [div_lt_iff₀ (by positivity)] at hi
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show n ≤ 2 ^ (k + 1) * (2 ^ j * N) from mod_cast hi.le)
  have E : (Fin N → Bits (k + 1) → Bits (2 ^ j)) ≃ Bits n × Bits m := Fintype.equivOfCardEq (by simp [← pow_add, ← hm]; ring)
  obtain ⟨S, hS, mass, old, new⟩ := exists_letters mass (k + 1)
  obtain ⟨X, dear⟩ := H K A P _ _ Φ v (S.power N) (some ι E) hv (by grw [mass_power, mass, Nat.cast_pow]) (hS.power N)
  obtain ⟨d, ⟨X, r, h, far⟩, b⟩ := exists_moved hT hS old new hq.le c0 c1 X (le_trans (by simpa) dear)
  refine ⟨X, r, h, le_trans ?_ far⟩
  have b := pow_le_pow_left₀ (by positivity) b 2
  grw [← hL, mul_pow, mul_pow, pow_right_comm, Real.sq_sqrt two_pos.le, add_sq_le, mul_pow _ L, mul_pow q, Real.sq_sqrt N.cast_nonneg] at b
  grw [← lo] at small; rw [pow_succ _ k] at b
  linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ c * q ^ 2 * (2 ^ j * N) by positivity),
    mul_le_mul_of_nonneg_left small (show 0 ≤ (2 * d) ^ 2 + q ^ 2 * N * L ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hj (show 0 ≤ q ^ 2 * N by positivity)]

end Maass.HardSubspace₂.Volume
