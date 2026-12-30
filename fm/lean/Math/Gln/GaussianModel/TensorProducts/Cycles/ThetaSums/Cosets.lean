import Gln.GaussianModel.TensorProducts.Cycles.ThetaSums.RealWhittaker

noncomputable section
namespace GaussianTensorProducts.Cycle.Sample
open Grand Grand.𝔸 Grand.Limit Finset Matrix
open Chain (join)

variable {n M N d : ℕ} {K : Type} [CommRing K] {a b : Fin n → ℚˣ} {A A' : GL (Fin n) ℤ} {g : GL (Fin n) ℝ} {k : GL (Fin n) Zhat} {W : GL (Fin n) 𝔸 → ℂ}

def cast : GL (Fin n) ℤ →* GL (Fin n) K := GeneralLinearGroup.map (Int.castRingHom K)

theorem val_cast : (cast A : GL _ K).1 = A.1.map Int.cast := rfl

def diagonalUnits₃ : (Fin n → Kˣ) →* GL (Fin n) K := (Units.map (diagonalRingHom (Fin n) K).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

theorem val_diagonalUnits (a : Fin n → Kˣ) : (diagonalUnits₃ a).1 = diagonal fun i => (a i).1 := rfl

theorem diagonalUnits_inv_mul_mul_apply (a b : Fin n → Kˣ) (u : GL (Fin n) K) (i j) : ((diagonalUnits₃ a)⁻¹ * u * diagonalUnits₃ b).1 i j = (a i)⁻¹.1 * u.1 i j * b j := by
  simp only [← map_inv, Units.val_mul, val_diagonalUnits, mul_diagonal, diagonal_mul, Pi.inv_apply]

theorem conj_mem (a : Fin n → Kˣ) {u} (m : u ∈ unipotents n K) : (diagonalUnits₃ a)⁻¹ * u * diagonalUnits₃ a ∈ unipotents n K :=
  ⟨fun i j l => by rw [diagonalUnits_inv_mul_mul_apply, m.1 l]; simp, fun i => by rw [diagonalUnits_inv_mul_mul_apply, m.2]; simp⟩

theorem map_diagonalUnits₃ (f : ℚ →+* K) : GeneralLinearGroup.map f (diagonalUnits₃ a) = diagonalUnits₃ fun i => (a i).map f.toMonoidHom := Units.ext (diagonal_map f.map_zero)

theorem join_mul (g g' : GL (Fin n) ℝ) (k k') : join g k * join g' k' = join (g * g') (k * k') := by simp only [join, joinGL_mul, map_mul]

theorem join_apply (i j) : (join g k).1 i j = (g.1 i j, (k.1 i j).1) := rfl

theorem ratGL_cast : ratGL (cast A) = join (cast A) (cast A) := Units.ext <| Matrix.ext fun i j => map_intCast (algebraMap ℚ 𝔸) (A.1 i j)

theorem exists_triangular (B : Matrix (Fin n) (Fin n) ℤ) : ∃ A : GL (Fin n) ℤ, (A.1 * B).BlockTriangular id := by
  have op (A : GL (Fin n) ℤ) {i j} (ne : i ≠ j) (q) : ∃ A' : GL (Fin n) ℤ, ∀ k l, (A'.1 * B) k l = (A.1 * B) k l + if k = i then q * (A.1 * B) j l else 0 :=
    ⟨((isUnit_iff_isUnit_det (transvection i j q)).2 (by simp [det_transvection_of_ne _ _ ne])).unit * A, fun k l => by
      rw [Units.val_mul, IsUnit.unit_spec, mul_assoc]; by_cases e : k = i <;> simp [e]⟩
  suffices ∀ m ≤ n, ∃ A : GL (Fin n) ℤ, ∀ k l : Fin n, l < m → l < k → (A.1 * B) k l = 0 from (this n le_rfl).imp fun _ h k l => h k l l.2
  intro m lt
  induction m with
  | zero => simp
  | succ m ih =>
    let j : Fin n := ⟨m, lt⟩
    suffices ∀ s : Finset (Fin n), ∃ A : GL (Fin n) ℤ, ∀ k l, l < j ∨ l = j ∧ k ∈ s → l < k → (A.1 * B) k l = 0 from
      (this univ).imp fun _ h k l a => h k l (by grind)
    intro s
    induction s using Finset.induction with
    | empty => exact (ih (by omega)).imp fun _ h k l a => h k l (by grind)
    | insert i s _ ih =>
      obtain ⟨A, h⟩ := ih
      obtain le | lt := le_or_gt i j
      · exact ⟨A, by grind⟩
      induction e : ((A.1 * B) i j).natAbs using Nat.strong_induction_on generalizing A with
      | h r ih =>
        by_cases z : (A.1 * B) i j = 0; · exact ⟨A, fun k l a b => by have := h k l; clear h ih op; grind⟩
        obtain ⟨A₁, x⟩ := op A lt.ne (-(((A.1 * B) j j - 1) / (A.1 * B) i j))
        obtain ⟨A₂, y⟩ := op A₁ lt.ne' (-((A₁.1 * B) i j / (A₁.1 * B) j j))
        have p : (A₁.1 * B) j j = ((A.1 * B) j j - 1) % (A.1 * B) i j + 1 := by rw [x, ite_eq_left rfl, Int.emod_def]; ring
        have q : (A₂.1 * B) i j = (A₁.1 * B) i j % (A₁.1 * B) j j := by rw [y, ite_eq_left rfl, Int.emod_def]; ring
        have pos : 0 < (A₁.1 * B) j j := p ▸ Int.lt_add_one_of_le (Int.emod_nonneg _ z)
        refine ih _ ?_ A₂ (fun k l a b => ?_) rfl
        · have := Int.emod_lt ((A.1 * B) j j - 1) z; have := Int.emod_nonneg ((A₁.1 * B) i j) pos.ne'; have := Int.emod_lt_of_pos ((A₁.1 * B) i j) pos
          omega
        simp only [y, x, h k l a b]
        obtain a | ⟨rfl, a⟩ := a
        · simp [h j l (.inl a) a, h i l (.inl a) (a.trans lt)]
        simp [b.ne', show k ≠ i by rintro rfl; contradiction]

abbrev Coset (n : ℕ) := GL (Fin n) ℚ ⧸ unipotents n ℚ

def coset (a : Fin n → ℚˣ) (A : GL (Fin n) ℤ) : Coset n := (cast A * diagonalUnits₃ a : GL (Fin n) ℚ)

def Pos (a : Fin n → ℚˣ) : Prop := ∀ i, 0 < (a i).1

theorem exists_coset (x : Coset n) : ∃ a A, Pos a ∧ coset a A = x := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨d, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : Fin n × Fin n => γ.1 p.1 p.2
  choose B e using h
  obtain ⟨A, t⟩ := exists_triangular (.of fun i j => B (i, j))
  have tri : (cast A * γ).1.BlockTriangular id := fun i j l => by
    have := congrArg (algebraMap ℤ ℚ) (t l)
    simpa [mul_apply, e, val_cast, mul_left_comm _ (d : ℚ), ← Finset.mul_sum, -eq_intCast, -algebraMap_int_eq, eq_intCast _ (A.1 _ _)] using this
  have ne (i) : (cast A * γ).1 i i ≠ 0 := prod_ne_zero_iff.1 ((det_of_isUpperTriangular tri).symm.trans_ne (cast A * γ).det_ne_zero) i (mem_univ i)
  have (i : Fin n) : ∃ s : ℤˣ, 0 < (s.1 : ℚ) * (cast A * γ).1 i i := (ne i).lt_or_gt.elim (fun l => ⟨-1, by simpa using l⟩) fun l => ⟨1, by simpa using l⟩
  choose s pos using this
  refine ⟨fun i => .mk0 _ (pos i).ne', (diagonalUnits₃ s * A)⁻¹, pos, QuotientGroup.eq.2 ?_⟩
  rw [_root_.mul_inv_rev, map_inv, inv_inv, map_mul, ← map_inv, mul_assoc, mul_assoc]
  have v (a : Fin n → ℚˣ) (T : GL (Fin n) ℚ) (i j : Fin n) : (diagonalUnits₃ a * (cast (diagonalUnits₃ s) * T) : GL (Fin n) ℚ).1 i j = (a i).1 * (((s i).1 : ℚ) * T.1 i j) := by
    simp only [Units.val_mul, val_cast, val_diagonalUnits, diagonal_map Int.cast_zero, diagonal_mul]
  exact ⟨fun i j l => by rw [v, tri l]; simp, fun i => (v ..).trans (inv_mul_cancel₀ (pos i).ne')⟩

theorem coset_eq (p : Pos a) (q : Pos b) : coset a A = coset b A' ↔ a = b ∧ A⁻¹ * A' ∈ unipotents n ℤ := by
  rw [coset, coset, QuotientGroup.eq, show (cast A * diagonalUnits₃ a)⁻¹ * (cast A' * diagonalUnits₃ b) = (diagonalUnits₃ a)⁻¹ * cast (A⁻¹ * A') * diagonalUnits₃ b by simp [mul_assoc]]
  generalize A⁻¹ * A' = B
  refine ⟨fun ⟨t, o⟩ => ?_, fun ⟨e, m⟩ => e ▸ conj_mem a (unipotent_map (Int.castRingHom ℚ) m)⟩
  have tri : B.1.BlockTriangular id := fun i j l => by simpa [val_cast] using (diagonalUnits_inv_mul_mul_apply ..).symm.trans (t l)
  replace o (i) : B.1 i i * (b i).1 = a i := .symm <| by simpa [val_cast, mul_assoc, inv_mul_eq_one₀] using (diagonalUnits_inv_mul_mul_apply ..).symm.trans (o i)
  have one (i) : B.1 i i = 1 := Int.eq_one_of_dvd_one (Int.cast_pos.1 (pos_of_mul_pos_left ((o i).symm ▸ p i) (q i).le)).le
    ((dvd_prod_of_mem (fun i => B.1 i i) (mem_univ i)).trans (det_of_isUpperTriangular tri ▸ (isUnits_det_units B).dvd))
  exact ⟨funext fun i => Units.ext (by simpa [one] using (o i).symm), tri, one⟩

theorem exists_reduce {u : Mat n} (un : IsUnipotent u) : ∃ v ∈ unipotents n ℤ, ∀ k j, |(u * v.1.map Int.cast : Mat n) k j| ≤ 1 := by
  have (m) (le : m ≤ n) (x : Fin n → ℝ) : ∃ z : Fin n → ℤ, (∀ k : Fin n, m ≤ k → z k = 0) ∧ ∀ k : Fin n,
      |x k + (u *ᵥ (z ·)) k| ≤ if k < m then 1 else |x k| := by
    induction m generalizing x with
    | zero => exact ⟨0, by simp [← Pi.zero_def]⟩
    | succ m ih =>
      let l : Fin n := ⟨m, le⟩
      obtain ⟨z, a, b⟩ := ih (by omega) fun k => x k - u k l * ⌊x l⌋
      refine ⟨z - Pi.single l ⌊x l⌋, fun k h => by simp [a k (by omega), show k ≠ l by grind], fun k => le_trans (le_of_eq (congrArg _ ?_)) ((b k).trans ?_)⟩
      · simp [mulVec, dotProduct, mul_sub, Pi.single_apply]; ring
      obtain h | rfl | h := lt_trichotomy k l
      · simp [show k < m from h, le_of_lt (show k < m from h)]
      · simpa [un.2, l, Int.abs_fract] using (Int.fract_lt_one (x l)).le
      simp [show u k l = 0 from un.1 h, (show m < k from h).not_gt, (show m < k from h).not_ge]
  choose z a b using fun j : Fin n => this j j.2.le (u · j)
  obtain ⟨v, m, e⟩ := exists_inverse (n := n) (K := ℤ) (u := 1 + Matrix.of fun k j => z j k) ⟨fun k j (l : j < k) => by simp [a j k l.le, l.ne'], fun j => by simp [a]⟩
  refine ⟨v, m, fun k j => le_trans (le_of_eq (congrArg _ ?_)) ((b j k).trans ?_)⟩
  · simp [e, mul_apply, mulVec, dotProduct, mul_add, sum_add_distrib, one_apply]
  have := un.2 j; have : j < k → u k j = 0 := @un.1 k j
  clear a b; grind

theorem coset_mul (p : Pos a) (m : A' ∈ unipotents n ℤ) : coset a (A * A') = coset a A := ((coset_eq p p).2 (by simpa)).symm

theorem exists_residue (ne : M ≠ 0) : ∃ r : GL (Fin n) Zhat →* GL (Fin n) (ZMod M), ∀ k (A : GL (Fin n) ℤ), Congr M k A.1 ↔ r k * cast A = 1 := by
  obtain ⟨f, h⟩ := (Grand.Window.mk 1 M M (one_mul M) ne).exists_residue
  refine ⟨GeneralLinearGroup.map f, fun k A => ?_⟩
  rw [Units.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => (dvd_iff_mem.trans (h _).symm).trans ?_
  simp [sub_eq_zero, mul_apply, val_cast, one_apply, apply_ite f]

variable (n) in
structure Residues (M : ℕ) (s : Finset (GL (Fin n) Zhat)) : Prop where
  card : #s ≤ (M ^ n) ^ n
  mem (k : GL (Fin n) Zhat) (A : GL (Fin n) ℤ) : ∃ l ∈ s, ∃ u ∈ unipotents n ℤ, Congr M (l⁻¹ * k) (A * u).1
  unique {k l l' : GL (Fin n) Zhat} {A u : GL (Fin n) ℤ} : l ∈ s → l' ∈ s → u ∈ unipotents n ℤ → Congr M (l⁻¹ * k) A.1 →
    (Congr M (l'⁻¹ * k) (A * u).1 ↔ l = l' ∧ ∃ V, upper M V = u.1)

theorem cast_eq_one (m : A ∈ unipotents n ℤ) : (cast A : GL _ (ZMod M)) = 1 ↔ ∃ V, upper M V = A.1 := by
  rw [Units.ext_iff, ← Matrix.ext_iff, val_cast]
  refine ⟨fun h => ?_, fun ⟨V, e⟩ i j => by simp [← e, upper, one_apply]⟩
  have (i j : Fin n) : (M : ℤ) ∣ (A.1 - 1) i j := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simpa [one_apply, sub_eq_zero] using h i j)
  choose V e using this
  refine ⟨fun j i => V (i.castLE j.2.le) j, Matrix.ext fun i j => ?_⟩
  obtain l | rfl | l := lt_trichotomy i j
  · simp [upper, pad, l, ← e]
  · simp [upper, pad, m.2]
  simp [upper, pad, l.ne', l.not_gt, m.1 l]

variable (n) in
theorem exists_residues (ne : M ≠ 0) : ∃ s, Residues n M s := by
  have := NeZero.mk ne
  obtain ⟨r, h⟩ := exists_residue (n := n) ne
  let f k : GL (Fin n) (ZMod M) ⧸ (unipotents n ℤ).map cast := r k
  obtain ⟨s, -, b⟩ := Set.exists_subset_bijOn .univ f
  lift s to Finset (GL (Fin n) Zhat) using Set.Finite.of_finite_image (Set.toFinite _) b.injOn
  replace h (l k) (A : GL (Fin n) ℤ) : Congr M (l⁻¹ * k) A.1 ↔ r l = r k * cast A := by rw [h, map_mul, map_inv, mul_assoc, inv_mul_eq_one]
  refine ⟨s, ?_, fun k A => ?_, fun {k l l' A u} x y m c => ?_⟩
  · simpa using card_le_card_of_injOn (s := s) (t := univ) (fun k i j => (r k).1 i j) (fun _ _ => mem_univ _) fun _ x _ y e =>
      b.injOn x y (congrArg QuotientGroup.mk (Units.ext e))
  · obtain ⟨l, m, e⟩ := b.surjOn ⟨k * cast A, trivial, rfl⟩
    obtain ⟨u, x, e⟩ := QuotientGroup.eq.1 e.symm
    have : r (cast A) = cast A := by simpa using (h (cast A) 1 A).1 fun i j => by rw [mul_one, ← val_cast, Units.inv_mul]; simp
    exact ⟨l, m, u, x, by rw [h, map_mul, e, map_mul, this]; group⟩
  rw [h, map_mul, ← mul_assoc, ← (h ..).1 c, ← cast_eq_one m]
  refine ⟨fun e => ?_, fun e => by simp [e]⟩
  obtain rfl := b.injOn x y (QuotientGroup.eq.2 ⟨u, m, by simp [e]⟩)
  simpa using e

def Twists (W : GL (Fin n) 𝔸 → ℂ) : Prop := ∀ h {u}, u ∈ unipotents n 𝔸 → W (h * u) = psi (superTrace u.1) * W h

def slice (W : GL (Fin n) 𝔸 → ℂ) (a : Fin n → ℚˣ) (k : GL (Fin n) Zhat) (t : Mat n) : ℂ := if t.det = 0 then 0 else W (join (unit t) k * ratGL (diagonalUnits₃ a))

theorem slice_val : slice W a k g.1 = W (join g k * ratGL (diagonalUnits₃ a)) := by rw [slice, ite_eq_right g.det_ne_zero, Units.ext (val_unit g.det_ne_zero)]

def pred (j : Fin n) : Fin n := ⟨j - 1, by omega⟩

def ratio (a : Fin n → ℚˣ) (j : Fin n) : ℚ := (a (pred j)).1⁻¹ * a j

theorem superTrace_eq (u : Matrix (Fin n) (Fin n) K) : superTrace u = ∑ j : Fin n, if j.1 = 0 then 0 else u (pred j) j := by
  rw [superTrace, sum_comm]
  exact sum_congr rfl fun j _ => (Fintype.sum_eq_single (pred j) fun i ne => ite_eq_right (by grind [pred])).trans (by grind [pred])

theorem Twists.whittaker_mul_diagonalUnits (t : Twists W) (h) {u v} (x : u ∈ unipotents n ℝ) (y : v ∈ unipotents n Zhat) : W (h * join u v * ratGL (diagonalUnits₃ a)) =
    (∏ j : Fin n, if j.1 = 0 then 1 else ee (ratio a j * u.1 (pred j) j) * psi (0, algebraMap ℚ 𝔸f (ratio a j) * v.1 (pred j) j)) * W (h * ratGL (diagonalUnits₃ a)) := by
  have m : join u v ∈ unipotents n 𝔸 := ⟨fun i j l => by rw [join_apply, x.1 l, y.1 l]; rfl, fun i => by rw [join_apply, x.2, y.2]; rfl⟩
  rw [show h * join u v * ratGL (Sample.diagonalUnits₃ a) = h * ratGL (Sample.diagonalUnits₃ a) * ((ratGL (Sample.diagonalUnits₃ a))⁻¹ * join u v * ratGL (Sample.diagonalUnits₃ a)) by group,
    ratGL, map_diagonalUnits₃, t _ (conj_mem _ m), superTrace_eq]
  have (s : Finset (Fin n)) (f : Fin n → 𝔸) : (psi (∑ j ∈ s, f j) : ℂ) = ∏ j ∈ s, (psi (f j) : ℂ) := by
    induction s using cons_induction <;> simp [*, coe_psi_add]
  rw [this]; congr! 2 with j
  split_ifs; · simp
  rw [diagonalUnits_inv_mul_mul_apply, join_apply, ee, ← Circle.coe_mul, ← psi_pair, mul_right_comm]
  change (psi (algebraMap ℚ 𝔸 (a (pred j))⁻¹.1 * algebraMap ℚ 𝔸 (a j) * _) : ℂ) = _
  rw [← map_mul, Units.val_inv_eq_inv_val]; rfl

theorem Twists.slice_mul (w : Twists W) (t) {u : Mat n} (un : IsUnipotent u) : slice W a k (t * u) = phase (ratio a ·) u * slice W a k t := by
  by_cases z : t.det = 0; · simp [slice, z]
  obtain ⟨u, m, rfl⟩ := exists_inverse un
  rw [← val_unit z, ← Units.val_mul, slice_val, slice_val]
  nth_rw 1 [← mul_one k]
  rw [← join_mul, w.whittaker_mul_diagonalUnits _ m (one_mem _), phase]
  congr! 2 with j
  split_ifs with e; · simp [dotProduct, cosetFrequency, e]
  rw [dotProduct, Fintype.sum_eq_single (pred j) fun i ne => mul_eq_zero_of_left (ite_eq_right (by grind [pred])) _, cosetFrequency, ite_eq_left (by grind [pred])]
  simp [show pred j ≠ j by grind [pred], Prod.mk_zero_zero]

theorem level_eq (l : HasLevel N W) {k' : GL (Fin n) Zhat} (h : ∀ i j, (N : Zhat) ∣ (k'.1 - 1) i j) (x) : W (join g (k * k') * x) = W (join g k * x) := by
  rw [← l (k * k' * k⁻¹) (fun i j => ?_) (join g k * x), ← mul_assoc, join_mul]; · simp
  rw [show (k * k' * k⁻¹).1 - 1 = k.1 * (k'.1 - 1) * k⁻¹.1 by rw [mul_sub_one, sub_mul, k.mul_inv]; rfl]
  simp only [mul_apply]
  exact dvd_sum fun _ _ => (dvd_sum fun _ _ => (h ..).mul_left _).mul_right _

theorem Twists.exists_int (w : Twists W) (l : HasLevel N W) (ne : W (join g k * ratGL (Sample.diagonalUnits₃ a)) ≠ 0) (j) : ∃ m : ℤ, m = ratio a j * N := by
  by_cases z : j.1 = 0; · exact ⟨N, by simp [ratio, show pred j = j by grind [pred]]⟩
  have lt : pred j < j := by grind [pred]
  obtain ⟨v, m, e⟩ := exists_inverse (n := n) (K := Zhat) (u := 1 + Matrix.single (pred j) j (N : Zhat)) ⟨fun i l (a : l < i) => by
    rw [Matrix.add_apply, one_apply_ne a.ne', single_apply_of_ne _ _ _ _ _ (by omega), add_zero], fun i => by
    rw [Matrix.add_apply, one_apply_eq, single_apply_of_ne _ _ _ _ _ (by omega), add_zero]⟩
  have := w.whittaker_mul_diagonalUnits (a := a) (join g k) (one_mem _) m
  rw [join_mul, mul_one, level_eq l fun _ _ => by rw [e, add_sub_cancel_left, Matrix.single_apply]; split_ifs <;> simp, right_eq_mul₀ ne,
    Fintype.prod_eq_single j fun i a => ite_eq_left_iff.2 fun b => by simp [e, a.symm, show pred i ≠ i by grind [pred], Prod.mk_zero_zero]] at this
  exact algebraMap_mem_Zhat.1 (psi_finite_eq_one.1 (Circle.ext (by simpa [z, e, lt.ne] using this)))

theorem of_framed {S H u} (m : u ∈ unipotents n 𝔸) (f : Framed S H (join g k * ratGL (diagonalUnits₃ a) * u)) (z : 0 ∉ S) :
    (∃ d ∈ S, d ≤ H ∧ ∀ i, (∃ x : ℤ, x = d * (a i).1) ∧ (∃ x : ℤ, x = d * (a i).1⁻¹) ∧ |((a i).1 : ℝ)| ≤ H ∧ |((a i).1 : ℝ)⁻¹| ≤ H) ∧ Reduced (n * (H * H)) g.1 := by
  obtain ⟨d, s, le, den⟩ := f.den
  have e : finiteGL (join g k * ratGL (diagonalUnits₃ a) * u) = GeneralLinearGroup.map Zhat.subtype k * finiteGL (ratGL (diagonalUnits₃ a) * u) := by rw [mul_assoc, map_mul, join, finiteGL_joinGL]
  have x (i) : ∃ x : ℤ, x = d * (a i).1 := algebraMap_mem_Zhat.1 <| by
    have : d * (finiteGL (ratGL (diagonalUnits₃ a) * u)).1 i i ∈ Zhat := by
      rw [← inv_mul_eq_of_eq_mul e, Units.val_mul, mul_apply, Finset.mul_sum]
      exact sum_mem fun j _ => by rw [mul_left_comm]; exact mul_mem (k⁻¹.1 i j).2 (den j i).1
    change d * ((ratGL (diagonalUnits₃ a) * u).1 i i).2 ∈ Zhat at this
    simpa [ratGL, map_diagonalUnits₃, val_diagonalUnits, m.2] using this
  have y (i) : ∃ x : ℤ, x = d * (a i).1⁻¹ := algebraMap_mem_Zhat.1 <| by
    have : d * (finiteGL (ratGL (diagonalUnits₃ a) * u))⁻¹.1 i i ∈ Zhat := by
      rw [← inv_mul_eq_of_eq_mul e, _root_.mul_inv_rev, Units.val_mul, mul_apply, Finset.mul_sum]
      exact sum_mem fun j _ => by rw [← mul_assoc]; exact mul_mem (den i j).2 (k.1 j i).2
    change d * ((u⁻¹.1 * (ratGL (diagonalUnits₃ a⁻¹)).1) i i).2 ∈ Zhat at this
    rw [ratGL, map_diagonalUnits₃, val_diagonalUnits, mul_diagonal, (inv_mem m).2, one_mul] at this
    rwa [map_mul, map_natCast, ← Units.val_inv_eq_inv_val]
  have key {q : ℚ} (ne : q ≠ 0) : (∃ x : ℤ, x = d * q) → |(q : ℝ)⁻¹| ≤ H := fun ⟨x, e⟩ => le_trans (by
    have := one_le_abs (Int.cast_ne_zero.1 (e ▸ mul_ne_zero (Nat.cast_ne_zero.2 (ne_of_mem_of_not_mem s z)) ne))
    rwa [show (x : ℝ) = d * q from mod_cast e, abs_mul, Nat.abs_cast, ← inv_le_iff_one_le_mul₀ (by positivity), ← abs_inv] at this) le
  have l (i) : |((a i).1 : ℝ)| ≤ H ∧ |((a i).1 : ℝ)⁻¹| ≤ H := ⟨by simpa using key (by simp) (y i), key (by simp) (x i)⟩
  let b i := (a i)⁻¹.map (Rat.castHom ℝ).toMonoidHom
  refine ⟨⟨d, s, le, fun i => ⟨x i, y i, l i⟩⟩, _, _, small_mul (g := realGL (join g k * ratGL (diagonalUnits₃ a) * u)) (t := diagonalUnits₃ b) f.real fun i j => ?_,
    conj_mem b (u := realGL u⁻¹) (unipotent_map (RingHom.fst ℝ 𝔸f) (inv_mem m)), ?_⟩
  · rw [← map_inv, val_diagonalUnits, val_diagonalUnits]; by_cases e : i = j; exacts [by simpa [e, b] using (l j).symm, by simpa [e] using d.cast_nonneg.trans le]
  have : realGL (ratGL (diagonalUnits₃ a)) = (diagonalUnits₃ b)⁻¹ := map_diagonalUnits₃ (Rat.castHom ℝ)
  rw [← Units.val_mul, map_mul, map_mul, this, map_inv, join, realGL_joinGL]; congr 1; group

set_option maxHeartbeats 400000 in
open Classical in
theorem sum_cosets {D : Finset (Fin n → ℚˣ)} {L} {Ψ : (Fin n → ℚˣ) × GL (Fin n) Zhat → Mat n → ℂ} {T : _ → ℂ} {S} {H H' B B' δ δ' : ℝ} (w : Twists W)
    (level : HasLevel M W) (ne : M ≠ 0) (res : Residues n M L) (pos : ∀ a ∈ D, Pos a) (small : IsSmall B g) (le : H' ≤ B') (nonneg : 0 ≤ δ)
    (sum : ∀ x ∈ D ×ˢ L, HasSum (fun A => if Congr M (x.2⁻¹ * k) A then Ψ x (g.1 * A.map Int.cast) else 0) (T x))
    (supp : ∀ x ∈ D ×ˢ L, ∀ A : Matrix (Fin n) (Fin n) ℤ, Ψ x (g.1 * A.map Int.cast) ≠ 0 → IsUnit A ∧ Reduced B' (g.1 * A.map Int.cast))
    (approx : ∀ x ∈ D ×ˢ L, Averages M H' δ (slice W x.1 x.2) (Ψ x))
    (framed : ∀ g k a, Pos a → W (join g k * ratGL (diagonalUnits₃ a)) ≠ 0 → ∀ u ∈ unipotents n 𝔸, Framed S H (join g k * ratGL (diagonalUnits₃ a) * u) → a ∈ D ∧ Reduced H' g.1)
    (tail : ∀ s : Finset (Coset n), (∀ γ ∈ s, ∀ u ∈ unipotents n 𝔸, ¬Framed S H (join g k * ratGL γ.out * u)) → ∑ γ ∈ s, ‖W (join g k * ratGL γ.out)‖ ≤ δ') :
    ‖poincare W (join g k) - ∑ x ∈ D ×ˢ L, T x‖ ≤ #D * #(cube n (n * (B * (n * (B' * 1))))) * δ + δ' := by
  let F (x : (Fin n → ℚˣ) × GL (Fin n) Zhat) (A : GL (Fin n) ℤ) := if Congr M (x.2⁻¹ * k) A.1 then Ψ x (g.1 * A.1.map Int.cast) else 0
  let V (γ : Coset n) := ∑ x ∈ D ×ˢ L, ∑' A : coset x.1 ⁻¹' {γ}, F x A
  have all : HasSum V (∑ x ∈ D ×ˢ L, T x) := hasSum_sum fun x m => by
    have h := sum x m
    rw [← Units.val_injective.hasSum_iff] at h
    · exact HasSum.tsum_fiberwise (f := F x) h (coset x.1)
    intro A no
    rw [show Ψ x _ = 0 from of_not_not fun z => no (supp x m A z).1, ite_self]
  let X := (D ×ˢ cube n (n * (B * (n * (B' * 1))))).image fun x => coset x.1 (Function.invFun Units.val (.of x.2))
  let P (γ : Coset n) := ∀ u ∈ unipotents n 𝔸, ¬Framed S H (join g k * ratGL γ.out * u)
  suffices ∀ γ, ‖W (join g k * ratGL γ.out) - V γ‖ ≤ (if γ ∈ X then δ else 0) + if P γ then ‖W (join g k * ratGL γ.out)‖ else 0 by
    have l (s) : ∑ γ ∈ s, ‖W (join g k * ratGL γ.out) - V γ‖ ≤ #D * #(cube n (n * (B * (n * (B' * 1))))) * δ + δ' := by
      grw [sum_le_sum fun γ _ => this γ, sum_add_distrib, ← sum_filter P, tail _ fun _ m => (mem_filter.1 m).2, sum_ite_mem, sum_const, nsmul_eq_mul,
        card_le_card inter_subset_right, card_image_le, card_product, Nat.cast_mul]
    have s := (Summable.of_norm (summable_of_sum_le (fun _ => norm_nonneg _) l)).hasSum
    rw [poincare, ((s.add all).congr_fun fun _ => (sub_add_cancel ..).symm).tsum_eq, add_sub_cancel_right]
    exact le_of_tendsto' s.norm fun s => (norm_sum_le ..).trans (l s)
  intro γ
  obtain ⟨a, A, l, p, ml, c, rfl⟩ : ∃ a A l, Pos a ∧ l ∈ L ∧ Congr M (l⁻¹ * k) A.1 ∧ coset a A = γ :=
    let ⟨a, A, p, e⟩ := exists_coset γ; let ⟨l, m, _, u, c⟩ := res.mem k A; ⟨a, _, l, p, m, c, (coset_mul p u).trans e⟩
  obtain ⟨u, out⟩ := QuotientGroup.mk_out_eq_mul (unipotents n ℚ) (cast A * diagonalUnits₃ a)
  have mu : ratGL u.1 ∈ unipotents n 𝔸 := unipotent_map (algebraMap ℚ 𝔸) u.2
  replace out : join g k * ratGL (coset a A).out = join (g * cast A) (k * cast A) * ratGL (diagonalUnits₃ a) * ratGL u.1 := by
    simp only [coset, out, map_mul, ratGL_cast, ← mul_assoc, join_mul]
  have val : W (join g k * ratGL (coset a A).out) = W (join (g * cast A) (k * cast A) * ratGL (diagonalUnits₃ a)) := by
    rw [out, w _ mu, show superTrace (ratGL u.1).1 = algebraMap ℚ 𝔸 (superTrace u.1.1) by
      simp only [superTrace, map_sum, apply_ite (algebraMap ℚ 𝔸), map_zero]; rfl, psi_algebraMap]
    simp
  have far (no : ¬(a ∈ D ∧ Reduced H' (g * cast A).1)) :
      (if P (coset a A) then ‖W (join g k * ratGL (coset a A).out)‖ else 0) = ‖W (join g k * ratGL (coset a A).out)‖ :=
    ite_eq_left_iff.2 fun h => (norm_eq_zero.2 (of_not_not fun z => h fun v m f => no (framed _ _ a p (val ▸ z) _ (mul_mem mu m) (by rwa [← mul_assoc, ← out])))).symm
  have only {x} (m : x ∈ D ×ˢ L) {A'} (e : coset x.1 A' = coset a A) (z : F x A' ≠ 0) : x = (a, l) ∧ ∃ U, upper M U = (A⁻¹ * A').1 := by
    obtain ⟨e, un⟩ := (coset_eq p (pos _ (mem_product.1 m).1)).1 e.symm
    exact ((res.unique ml (mem_product.1 m).2 un c).1 (by rw [mul_inv_cancel_left]; exact (ite_ne_right_iff.1 z).1)).imp_left fun k => Prod.ext e.symm k.symm
  have rest {x} (m : x ∈ D ×ˢ L) (z : x ≠ (a, l)) : ∑' A' : coset x.1 ⁻¹' {coset a A}, F x A' = 0 :=
    (tsum_congr fun A' => of_not_not fun h => z (only m A'.2 h).1).trans tsum_zero
  have z : 0 ≤ if coset a A ∈ X then δ else 0 := by positivity
  by_cases ma : a ∈ D; swap
  · rwa [far (ma ·.1), show V _ = 0 from sum_eq_zero fun x m => rest m fun e => ma (mem_product.1 (e ▸ m)).1, sub_zero, le_add_iff_nonneg_left]
  have m := mk_mem_product ma ml
  obtain ⟨q, ⟨q0, q1⟩, one, v, hv, near⟩ := approx _ m (g * cast A).1
  choose U mU eU using fun V => exists_inverse (unipotent_upper (n := n) M V)
  have mul (V) : g.1 * (A * U V).1.map Int.cast = (g * cast A).1 * (upper M V).map Int.cast := by rw [← eU, ← val_cast, map_mul]; exact (mul_assoc ..).symm
  have : V (coset a A) = v := by
    simp only [V]
    rw [sum_eq_single_of_mem (a, l) m fun x a b => by exact rest a b, ← hv.tsum_eq]
    let e (V : Upper n) : coset a ⁻¹' {coset a A} := ⟨A * U V, by rw [Set.mem_preimage, coset_mul p (mU V)]; exact Set.mem_singleton _⟩
    have inj : e.Injective := fun V V' h => funext₂ fun j i => by
      have := congrArg (fun u : GL (Fin n) ℤ => u.1 (i.castLE j.2.le) j) (show U V = U V' by simpa [e] using h)
      simpa [eU, upper, pad, ne, show i.castLE j.2.le < j from i.2] using this
    rw [← inj.tsum_eq (f := fun A' => F (a, l) A')]
    · refine tsum_congr fun V => ?_
      simp only [F, e, (res.unique ml ml (mU V) c).2 ⟨rfl, V, (eU V).symm⟩, ↓reduceIte, mul]
    intro A' z
    obtain ⟨V, h⟩ := (only m (A' := A') A'.2 z).2
    exact ⟨V, Subtype.ext (show A * U V = A' from eq_inv_mul_iff_mul_eq.1 (Units.ext ((eU V).trans h)))⟩
  have same := level_eq (g := g * cast A) (k := l) (k' := l⁻¹ * k * cast A) level (by rwa [Units.val_mul, val_cast]) (ratGL (diagonalUnits₃ a))
  rw [mul_assoc l⁻¹, mul_inv_cancel_left] at same
  simp only [slice_val, ← same, ← val] at near
  rw [this]
  by_cases r : Reduced B' (g * cast A).1; swap
  · rwa [far fun h => r (h.2.imp fun _ => .imp fun _ => .imp_left (small_mono · le)),
      hv.unique (hasSum_zero.congr_fun fun V => of_not_not fun z => r (.of_mul (unipotent_real M V) (mul V ▸ (supp _ m _ ((mul V).symm ▸ z)).2))),
      sub_zero, le_add_iff_nonneg_left]
  have mem : coset a A ∈ X := by
    obtain ⟨t, u, s, un, e⟩ := r
    obtain ⟨v, m, b⟩ := exists_reduce un
    refine mem_image.2 ⟨(a, of.symm (A * v).1), mk_mem_product ma (mem_cube fun i j => ?_), by
      simp only [Equiv.apply_symm_apply, Function.leftInverse_invFun Units.val_injective _, coset_mul p m]⟩
    have := abs_mul_le (small · · |>.2) (abs_mul_le (s · · |>.1) b) i j
    rwa [← mul_assoc t.1, e, ← val_cast, ← Units.val_mul, ← Units.val_mul, mul_assoc, inv_mul_cancel_left, ← map_mul] at this
  rw [ite_eq_left mem]
  by_cases r : Reduced H' (g * cast A).1
  · exact le_add_of_le_of_nonneg (by simpa only [one r, Complex.ofReal_one, one_mul] using near) (by positivity)
  rw [far (r ·.2), add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add ?_ near)
  rw [← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

end GaussianTensorProducts.Cycle.Sample
