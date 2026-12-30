import Gln.GaussianModel.RankTwo.Planes.Directions
import Gln.GaussianModel.RankTwo.Planes.LegScaling
import Gln.GaussianModel.RankTwo.Lattices.NeighbourEquidistribution

namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices Real Filter NumberField
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {r s w : Leg} {h : ℝ} {p : RayPrime}

theorem exists_bubbles (p : RayPrime) (B : G) (j) :
    ∃ σ : Fin p ↪ Option (Fin p), ∀ b, neighbourLattice₂ p (B * hop (.unit j) : G) (σ b) = (B * upper (b : Adele) * hop (.unit j * p.leg) : G) := by
  have (b : Fin p) : ∃ i, neighbourLattice₂ p (B * hop (.unit j) : G) i = (B * upper (b : Adele) * hop (.unit j * p.leg) : G) := by
    have e := ((carries_zero.2 (ofInt_mem (.upper b))).conj_unit j).mk_eq (B * dil (.unit j))
    have := sheet_mem_range_neighbour p (B * upper (b : Adele) * dil (.unit j)) (Leg.unit j).cls
    simp only [mul_assoc, mul_inv_cancel_left, zero_add, ofInt_upper, map_natCast] at e this
    simpa only [e, hop, dil_mul, mul_assoc] using! this
  choose σ e using this
  refine ⟨⟨σ, fun a b h => ?_⟩, e⟩
  have := QuotientGroup.eq.1 ((e a).symm.trans ((congrArg _ h).trans (e b)))
  have := (conj_heckeMatrix_mem_iff (r := .unit j * p.leg) (γ := ofInt ((IntMat.upper a)⁻¹ * .upper b))).1 (by
    simpa only [mul_assoc, mul_inv_rev, inv_mul_cancel_left, map_mul, map_inv, ofInt_upper, map_natCast] using this)
  have := (conj_mem_iff p (γ := (IntMat.upper a)⁻¹ * .upper b)).1 (conj_heckeMatrix_mem_iff.2 (by
    simpa [mul_comm (Leg.unit j), Leg.unit_neg, dil_mul, dil_inv, mul_assoc] using this.conj_unit (-j)))
  simpa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, Fin.val_inj, eq_comm] using keeps_gen_eq_iff.1 (QuotientGroup.eq.2 this)

theorem Congruent.carries {g e} (c : Carries g 0 e) (B) {x y : FldInt} (m : x * g 1 1 = y * g 0 1) (a : p.residue x = 0) (b : p.residue y ≠ 0)
    (l : (w : ℝ) ≤ s) (big : ⌊(s : ℝ) / w⌋₊ < p) (k : 0 ≤ h) : Congruent W (power W p (h * w)) h ⟨B * g, s, w, 0⟩ (.on e B s w 0) := by
  have unit {y : FldInt} (b : p.residue y ≠ 0) : ‖p.toPadic y‖ = 1 := p.notMem_iff_norm.1 (p.mem_ideal.not.2 b)
  have n : (y : Fld) ≠ 0 := fun z => by simpa [z] using unit b
  have small : Spot.abs (some p.ideal) (x / y : Fld) ≤ exp (-log p) := by
    rw [abs_ray, map_div₀, norm_div, unit b, div_one, ← abs_ray]
    simpa using! abs_le_of_mem (𝔭 := p.ideal) (j := 1) (by simpa using p.mem_ideal.2 a)
  refine (map_zero datum.emb ▸ directionsOn (c := e) (B := B) datum.emb 0 (x / y) {p.ideal} (fun _ => log p) l k (fun _ i => ?_) (by simp [power])
    (.inr fun _ i => by rw [Finset.mem_singleton.1 i]; exact ⟨.id _, rfl, p.mu_notMem⟩)).symm.congr (.carries l c ((n.isUnit.map toArch).mul_left_cancel ?_)) .refl
  · obtain rfl := Finset.mem_singleton.1 i
    refine ⟨(log_prime_pos p).le, fun k le => ⟨by simpa using abs_choose_int (K := Fld) 0 k, le_trans ?_ small⟩⟩
    have := unit (y := k.factorial) (by simpa [ZMod.natCast_eq_zero_iff, p.2.dvd_factorial] using (Nat.le_floor le).trans_lt big)
    simp only [map_natCast] at this
    simpa only [abs_ray, map_natCast, this, one_mul, zero_sub, map_neg, norm_neg] using
      abs_choose_sub (α := 0) (by simp [abs_ray]) (small.trans (exp_le_one_iff.2 (neg_nonpos.2 (log_prime_pos p).le))) k
  · rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ n]; exact congrArg Prod.fst m

theorem eventually_residue {x : FldInt} (n : x ≠ 0) : ∀ᶠ p : RayPrime in cofinite, p.residue x ≠ 0 :=
  (tendsto_prime.eventually_gt_atTop _).mono fun p l z => l.not_ge (p.le_norm_of_mem n (p.mem_ideal.2 z))

theorem eventually_short (C : ℝ) : ∀ᶠ p : RayPrime in cofinite, ∀ (n : FldInt) (x : Adele), ‖x‖ ≤ C → n = p.leg.root * x → p.residue n = 0 → n = 0 := by
  filter_upwards [(tendsto_fldRoot.comp tendsto_prime).eventually_gt_atTop (Leg.maxSkew * C)] with p big n x l e z
  refine by_contra fun n => (p.le_norm_of_mem n (p.mem_ideal.2 z)).not_gt ?_
  rw [← fldRoot_pow (prime_pos p), pow_mul, e]
  refine pow_lt_pow_left₀ ?_ (norm_nonneg _) fldDeg_pos.ne'
  have := Leg.one_le_maxSkew
  grw [norm_mul_le, p.leg.norm_root_le, p.skew_le, l, p.coe_leg, max_eq_right (one_le_fldRoot (one_lt_prime p).le), mul_right_comm, sq]
  exact mul_lt_mul_of_pos_right big (exp_pos _)

theorem exists_uniformiser (p : RayPrime) : ∃ c, p.residue c ≠ 0 ∧ p.nu * p.1 = p.gen * c :=
  (p.gen_dvd_iff.2 ⟨p.mem_ideal.2 (by simp), Ideal.mul_mem_right _ _ p.nu_mem⟩).imp fun c e => ⟨p.mem_ideal.not.1 (p.notMem_iff_norm.2 (by
    simpa [p.notMem_iff_norm.1 (p.mem_ideal (a := p.nu).not.2 (by simp)), p.2.ne_zero] using congrArg (fun x : FldInt => ‖p.toPadic x‖) e)), e⟩

theorem exists_cleared {ι : Type} [Finite ι] (x : ι → AuxInt) : ∃ d ≠ 0, ∃ y : ι → FldInt, ∀ i, (y i : Adele) = toAdele d * auxAdele (x i) := by
  obtain ⟨d, H⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers auxMu) x
  choose y e using H
  exact ⟨d, let ⟨_, e⟩ := d.2; e ▸ pow_ne_zero _ auxMu_ne_zero, y, fun i => by simpa [Algebra.smul_def] using congrArg auxAdele (e i)⟩

theorem eventually_bubble (j) (R : ℝ) : ∀ᶠ p : RayPrime in cofinite, ∀ γ : IntMat, ∃ A : Fin 2 → Fin 2 → ZMod p, A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 ∧ ∀ b z : ℤ,
    size (upper (b : Adele) * hop (.unit j * p.leg) * ofInt γ * upper (z : Adele)) ≤ R → ∃ n : ℤ, A 0 0 * z + A 0 1 = n * (A 1 0 * z + A 1 1) ∧
    ∀ (B) (s w : Leg), ∀ h ≥ (0 : ℝ), (w : ℝ) ≤ s → ⌊(s : ℝ) / w⌋₊ < p → Congruent W (power W p (h * w)) (h + h)
      ⟨B * (upper (b : Adele) * hop (.unit j * p.leg) * ofInt γ * upper (z : Adele)), s, w, 0⟩ ⟨B * upper ((b + p * n : ℤ) : Adele), .unit j * p.leg * s, w, 0⟩ := by
  have inj : Function.Injective toAdele := fun _ _ e => RingOfIntegers.ext (toArch.injective (congrArg Prod.fst e))
  obtain ⟨ε, val, -⟩ := exists_unit_gen j
  obtain ⟨v, v0, u, E⟩ := exists_cleared fun _ : Unit => (ε : AuxInt)
  replace E := val ▸ E ()
  generalize u () = u at E
  have u0 : u ≠ 0 := fun z => v0 (inj ((Leg.unit j).isUnit_val.mul_right_cancel (by simp [← E, z])))
  choose d d0 Ω clear using fun e => exists_cleared fun i : Fin 2 × Fin 2 => omegaMat ((Leg.unit j).cls + e) i.1 i.2
  filter_upwards [eventually_residue u0, eventually_residue v0, finite_isBoundedSheet.eventually_all.2 fun e _ => (eventually_residue (d0 e)).and
    ((Set.toFinite {1, Leg.mu}).eventually_all.2 fun t _ => eventually_short (‖v * (Leg.unit j).root * (d e * t.root)‖ * R))] with p u0 v0 H γ
  obtain ⟨d0, short⟩ := H _ (isBoundedSheet_cls p)
  specialize short γ.leg (by unfold IntMat.leg; split_ifs <;> simp)
  obtain ⟨c, c0, cof⟩ := exists_uniformiser p
  obtain ⟨g, eq⟩ : ∃ g, g = sheetMatrix (Leg.unit j * p.leg).cls * ofInt γ := ⟨_, rfl⟩
  obtain ⟨A, prop⟩ : ∃ A : Fin 2 → Fin 2 → FldInt, ∀ i k, toAdele (A i k) = d p.cls * γ.leg.root * g i k :=
    ⟨fun i k => Ω p.cls (i, 0) * γ 0 k + Ω p.cls (i, 1) * γ 1 k, fun i k => by
      simp only [eq, mul_entry, map_add, map_mul, clear, γ.coe_apply, sheetMatrix, ofAux_apply, legCls_mul]; ring⟩
  have det : p.residue (A 0 0 * A 1 1 - A 0 1 * A 1 0) ≠ 0 := by
    rw [@inj (_ - _) (d p.cls ^ 2 * γ.det) (by
      simp only [map_sub, map_mul, map_pow, prop, ← γ.val_leg, ← γ.leg.root_sq]; linear_combination (d p.cls * γ.leg.root) ^ 2 * det_eq g)]
    simpa [d0] using ne_zero_of_dvd_ne_zero p.residue_mu (map_dvd _ γ.det_dvd)
  generalize d p.cls * γ.leg.root = κ at prop short
  refine ⟨fun i k => p.residue (![u, v * c] i * A i k), fun z => mul_ne_zero (mul_ne_zero u0 (mul_ne_zero v0 c0)) det (by simp at z ⊢; grind), fun b z le => ?_⟩
  rw [hop, mul_assoc _ _ (ofInt γ), mul_assoc (dil _), ← eq] at le ⊢
  have node : p.residue (A 1 0 * z + A 1 1) ≠ 0 := fun o => by
    have key i := short ((upper b : SL(2, FldInt)) i 0 * p.gen * u * (A 0 0 * z + A 0 1) + (upper b : SL(2, FldInt)) i 1 * v * (A 1 0 * z + A 1 1)) _
      (norm_mul_le_of_le le_rfl ((abs_le_size _ i 1).trans le)) (by
        have x := (Leg.unit j * p.leg).root_mul_inv
        simp only [mul_entry, coe_dil, map_add, map_mul, prop, E, ← p.val_leg, ← Leg.root_sq, Leg.root_mul, map_intCast] at x ⊢
        generalize (Leg.unit j * p.leg)⁻¹.root = t at x ⊢
        clear * - x; fin_cases i <;> simp <;> grind) (by rw [map_add, map_mul _ _ (A 1 0 * _ + _), o]; simp)
    have x : A 1 0 * z + A 1 1 = 0 := by simpa [show v ≠ 0 from ne_zero_of_map v0] using key 1
    have y : A 0 0 * z + A 0 1 = 0 := by simpa [x, show u ≠ 0 from ne_zero_of_map u0] using key 0
    exact det ((congrArg _ (by linear_combination A 0 0 * x - A 1 0 * y)).trans (map_zero _))
  obtain ⟨n, e⟩ := ZMod.intCast_surjective (p.residue (u * (A 0 0 * z + A 0 1)) / (p.residue v * p.residue c * p.residue (A 1 0 * z + A 1 1)))
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero v0 c0) node)] at e
  simp only [map_add, map_mul, map_intCast] at e
  refine ⟨n, by simp; linear_combination -e, fun B s w h k l big => ?_⟩
  have conj : (dil (.unit j))⁻¹ * ((dil p.leg)⁻¹ * ofInt (.upper (p * n)) * dil p.leg) * dil (.unit j) = upper ((Leg.unit j * p.leg)⁻¹.val * (p * n)) := by
    simp only [← dil_inv, ← mul_assoc, ← dil_mul, ← mul_inv, ofInt_upper, dil_mul_upper]; simp [mul_assoc, ← dil_mul, Leg.val_mul, mul_left_comm]
  have car := (conj_heckeMatrix_mem_iff.1 ((conj_mem_iff p (γ := .upper (p * n))).2 (mem_keeps.2 (p.mem_ideal.2 (by simp))))).conj_unit j
  rw [conj, add_comm, ← legCls_mul] at car
  have far := (Congruent.stretch (W := W) (V := power W p (h * w)) (P := .on (Leg.unit j * p.leg).cls (B * upper ((b + p * n : ℤ) : Adele) * dil (.unit j * p.leg)) s w 0)
    rfl p 1 0 k (fun _ => by gcongr 2) nofun).congr .refl (.stretch (a := .unit j * p.leg) (b := 1) (by simp [-posn_apply]) (by rw [pow_zero]))
  have near := Congruent.carries W (car.inv.mul ((eq ▸ (carries_sheetMatrix _).mul (carries_zero.2 (ofInt_mem γ)) : Carries g 0 _).mul (carries_zero.2 (ofInt_mem (.upper z)))))
    (B * upper ((b + p * n : ℤ) : Adele) * dil (.unit j * p.leg)) (x := p.nu * u * (A 0 0 * z + A 0 1) - n * v * c * (A 1 0 * z + A 1 1)) (y := p.nu * u * (A 1 0 * z + A 1 1))
    ?_ (by simp; linear_combination -e) (by rw [map_mul]; exact mul_ne_zero (by simpa) node) l big k
  · generalize Leg.unit j * p.leg = q at near far ⊢
    convert near.trans far using 1
    · simp only [upper_inv, ← mul_assoc _ (upper _) (g * _), mul_assoc _ (dil q) (upper _), dil_mul_upper, mul_neg, ← mul_assoc q.val, q.val_mul_inv, one_mul]
      simp [mul_assoc, upper_add, ← upper_inv]
    · simp [Problem.stretch, dil_inv]
  have x : toAdele v * c = p.nu * u * (Leg.unit j * p.leg)⁻¹.val * p := by
    have := (Leg.unit j * p.leg).val_mul_inv
    replace cof := congrArg toAdele cof
    rw [Leg.val_mul, p.val_leg] at this
    rw [map_mul, map_mul, map_natCast] at cof
    rw [E]; linear_combination -v * c * this - v * (Leg.unit j).val * (Leg.unit j * p.leg)⁻¹.val * cof
  generalize (Leg.unit j * p.leg)⁻¹.val = t at x ⊢
  simp only [upper_inv, ofInt_upper, mul_entry, map_sub, map_add, map_mul, map_intCast, prop]
  clear * - x; simp; grind

theorem exists_nodes (B g : G) (l : (1 : ℝ) ≤ r) (k : 0 < h) (j) : ∃ c > (0 : ℝ), ∀ᶠ p : RayPrime in cofinite, ∀ m : ℕ, m ≤ c * p + 1 →
    ∃ Z : Finset ℤ, Z.card = m ∧ (Z : Set ℤ).Pairwise (fun t u => ¬(p : ℤ) ∣ t - u) ∧
      ∀ t ∈ Z, ∀ w : Leg, Congruent W (power W p (h * w)) (3 * h) ⟨g, r * w, w, 0⟩ ⟨B * upper (t : Adele), .unit j * p.leg * (r * w), w, 0⟩ := by
  classical
  let O : Set G := {x | move (x * g⁻¹) < h ∧ size (B⁻¹ * x) < size (B⁻¹ * g) + 1}
  have o : IsOpen O := (isOpen_lt (continuous_move.comp (continuous_mul_const _)) continuous_const).and
    (isOpen_lt (continuous_size.comp (continuous_const_mul _)) continuous_const)
  obtain ⟨c, c0, H⟩ := exists_pos_mul_le_ncard_neighbour_mem (QuotientGroup.isOpenMap_coe _ o) (.image _ ⟨g, by simpa [O]⟩) (B * hop (.unit j) : G)
  refine ⟨c / 2, half_pos c0, ?_⟩
  filter_upwards [H, tendsto_prime.eventually_gt_atTop r,
    (tendsto_prime.const_mul_atTop c0).eventually_ge_atTop 4, eventually_bubble W j (size (B⁻¹ * g) + 1)] with p H big four root m le
  obtain ⟨σ, e⟩ := exists_bubbles p B j
  let T : Finset (Fin p) := {b | neighbourLattice₂ p (B * hop (.unit j) : G) (σ b) ∈ (↑) '' O}
  have : {i | neighbourLattice₂ p (B * hop (.unit j) : G) i ∈ (↑) '' O}.ncard ≤ T.card + 1 := by
    refine (Set.ncard_le_ncard (t := (T.map σ ∪ (Finset.univ.map σ)ᶜ : Finset _)) fun i m => ?_).trans ?_
    · by_cases h : ∃ b, σ b = i
      · obtain ⟨b, rfl⟩ := h; simpa [T] using m
      · simp [h]
    grw [Set.ncard_coe_finset, Finset.card_union_le]; simp [Finset.card_compl]
  obtain ⟨S, sub, rfl⟩ := T.exists_subset_card_eq (n := m) (by rify at this ⊢; linarith)
  have node (b) (m : b ∈ S) : ∃ n : ℤ, ∀ w : Leg,
      Congruent W (power W p (h * w)) (3 * h) ⟨g, r * w, w, 0⟩ ⟨B * upper ((b + p * n : ℤ) : Adele), .unit j * p.leg * (r * w), w, 0⟩ := by
    obtain ⟨x, ⟨u, v⟩, f⟩ := (Finset.mem_filter.1 (sub m)).2
    obtain ⟨δ, rfl⟩ := mk_eq_mk.1 (f.trans (e _)).symm
    obtain ⟨A, -, H⟩ := root δ
    refine (H b 0 (by simpa [mul_assoc] using v.le)).imp fun n H w => ?_
    refine ((Congruent.near (h := h) ?_).trans (H.2 B (r * w) w h k.le (Leg.le_mul_left l)
      (by rwa [← Leg.coe_div, mul_div_cancel_right, Nat.floor_lt' p.2.ne_zero]))).mono (by linarith)
    simpa [mul_assoc] using (Near.of_move (P := ⟨g, r * w, w, 0⟩) _).mono u.le
  choose! n H using node
  have inj {a b : Fin p} (d : (p : ℤ) ∣ a + p * n a - (b + p * n b)) : a = b := by
    have := Int.modEq_iff_dvd.2 d
    simp only [Int.ModEq, Int.add_mul_emod_self_left] at this; norm_cast at this
    simpa [Nat.mod_eq_of_lt, Fin.val_inj] using this.symm
  refine ⟨S.image fun b : Fin p => b + p * n b, S.card_image_of_injective fun a b e => inj (by simp [e]), ?_, Finset.forall_mem_image.2 H⟩
  rw [Finset.coe_image]
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ ne d
  exact ne (by rw [inj d])

theorem exists_nodes' (B g : G) (l : (1 : ℝ) ≤ r) (k : 0 < h) : ∃ c > (0 : ℝ), ∀ᶠ p : RayPrime in cofinite, ∀ m : ℕ, m ≤ c * p + 1 →
    ∀ R, Beside h p.leg (R / r) → ∃ Z : Finset ℤ, Z.card = m ∧ (Z : Set ℤ).Pairwise (fun t u => ¬(p : ℤ) ∣ t - u) ∧
      ∀ t ∈ Z, ∀ w : Leg, Congruent W (power W p (h * w)) (4 * h) ⟨g, r * w, w, 0⟩ ⟨B * upper (t : Adele), R * w, w, 0⟩ := by
  choose c o H using exists_nodes W B g l k
  obtain ⟨S, units⟩ := exists_unit_class
  obtain ⟨d, o, min⟩ := (S.eventually_all.2 fun j _ => eventually_le_nhds (o j)).exists_gt
  refine ⟨d, o, (S.eventually_all.2 fun j _ => H j).mono fun p H m le R ⟨u, near⟩ => ?_⟩
  obtain ⟨j, i, v, e⟩ := units u
  refine (H j i m (by grw [← min j i, le])).imp fun Z ⟨a, b, c⟩ => ⟨a, b, fun t m w => ?_⟩
  have := (((c t m w).trans (.near (.of_scale (b := 1) near (by simpa using k.le)))).congr .refl (.unit_sq v)).mono (h' := 4 * h) (by linarith)
  convert this using 1
  refine Problem.ext rfl ?_ (one_mul _).symm rfl rfl
  rw [e]; ext : 1; simp only [Leg.log_mul, Leg.log_div]; abel

end RankTwoForms.Planes
