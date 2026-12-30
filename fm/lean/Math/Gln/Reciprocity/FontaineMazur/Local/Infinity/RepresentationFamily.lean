import Gln.Reciprocity.FontaineMazur.Local.Infinity.BoxFamily
import Gln.Reciprocity.FontaineMazur.Local.Lattice.RealCoordinates

noncomputable section

open Real NumberField FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Boxes FontaineMazurTheory.Local.Lattice

namespace FontaineMazurTheory.Local.Infinity.Family

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {M : ℕ → ℕ} [∀ k, NeZero (M k)] {H : Subgroup Gal(Ω/ℚ)} {B : Base}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : Rep T B ι} {σ : InfinitePlace B.E}

instance moderate_res : levels.Moderate (Res B) :=
  ⟨fun _ => inferInstance, levels.bounded_of_le B.unit fun k => ((log_card_res B k).trans (mul_comm ..)).le⟩

instance primes_res : BoundedPrimes (Res B) :=
  .of_dvd (A := fun _ => Res B 1) inferInstance fun k => ⟨k, dvd_of_eq <| Nat.cast_injective (R := ℝ) <|
    log_injOn_pos (Set.mem_Ioi.2 (Nat.cast_pos.2 Nat.card_pos)) (Set.mem_Ioi.2 (Nat.cast_pos.2 (pow_pos Nat.card_pos _)))
      (by rw [Nat.cast_pow, log_pow, log_card_res, log_card_res]; simp)⟩

instance primes_matrix {A : ℕ → Type} [BoundedPrimes A] : BoundedPrimes fun k => Matrix ι ι (A k) :=
  inferInstanceAs (BoundedPrimes fun k => ι → ι → A k)

variable (σ M) in
def radii (k : ℕ) (w : InfinitePlace B.E) : ℝ := if w = σ then log (M k) else 0

omit [∀ k, NeZero (M k)] in
theorem sum_radii (k : ℕ) : ∑ w, 2 * radii M σ k w = 2 * log (M k) := by simp [radii]

variable (V) in
def realMatrix (g : Pt K) : Matrix ι ι ℂ := ((exp (V.β * g.u) : ℝ) : ℂ) • V.real g.sheet

theorem norm_realMatrix_le (pos : 0 ≤ V.β) {g : Pt K} {R : ℝ} (mem : T.gal g.sheet ∈ V.sub) (le : g.u ≤ R) (i j) :
    ‖realMatrix V g i j‖ ≤ exp (V.β * R) := by
  grw [realMatrix, Matrix.smul_apply, norm_smul, V.norm_le mem, Complex.norm_of_nonneg (exp_pos _).le, le, mul_one]

variable (F : Far V σ True) (fit : ∀ k : ℕ, 2 * log (M k) ≤ k * B.unit)

include fit in
theorem readable (k : ℕ) : Readable B True k (M k) := .inr ⟨trivial, by linarith [fit k, log_natCast_nonneg (M k)]⟩

include fit in
variable (σ) in
theorem isShape : IsShape levels (fun k => k) M (radii M σ) :=
  ⟨small_of_nonpos fun k => by rw [sum_radii, sub_self], small_of_nonpos fun k => by rw [sum_radii]; exact sub_nonpos.2 (fit k)⟩

variable [levels.Moderate fun k => ZMod (M k)]

variable (B ι M) in
def entryHom (p : ι × ι) (k : ℕ) : Reg ι (Res B k) (M k) →+ RealDigits (M k) := (Matrix.entryAddMonoidHom _ p.1 p.2).comp (.snd _ _)

theorem entryHom_pair {β : ℕ → G.points.Pairing} (E : Model β) (p m z) :
    E.map (entryHom M B ι p) (E.pair m z) = E.map (fun _ => Matrix.entryAddMonoidHom _ p.1 p.2) z := by unfold entryHom; simp

theorem entryHom_leftMap {β : ℕ → G.points.Pairing} [∀ k, (β k).IsLocal] (E : Model β) {a : ℕ → Matrix ι ι ℂ} (h : MildEntries levels a) (m m' z p) :
    E.map (entryHom M B ι p) (E.pair m' (leftMap E a z)) =
      comb E (fun k => Matrix.blockDiagonal (fun _ : ι => a k) p) fun j => E.map (entryHom M B ι j) (E.pair m z) := by
  simp only [entryHom_pair, entry_leftMap E h, comb, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [Fintype.sum_eq_single p.2 fun t ne => by simp [ne.symm]]; simp

variable [BoundedPrimes fun k => ZMod (M k)] (pos : 0 ≤ V.β) (le : H ≤ V.sub)

@[reducible] def ofFar : Family T M H where
  ι := ι × ι
  ρ g := .blockDiagonal fun _ => realMatrix V g
  bound R i j := ⟨exp (V.β * R), fun g mem l => by
    rw [Matrix.blockDiagonal_apply]; split_ifs
    exacts [norm_realMatrix_le pos (le mem) l .., norm_zero.trans_le (exp_pos _).le]⟩
  V k := Reg ι (Res B k) (M k)
  A k := Matrix ι ι (Res B k)
  adic _ := .fst _ _
  coord := entryHom M B ι
  act γ _ := .mulLeft ((V.adic γ).map (Ideal.Quotient.mk _))
  act_one _ := AddMonoidHom.ext (by simp [V.adic_one])
  onto E a := ⟨E.pair a 0, by simp [entryHom_pair]⟩
  level := F.level
  start k := 3 * F.far k
  point := F.point (readable fit) (isShape σ fit)
  regular := F.isRegularFamily ..
  sharp far := (F.admits levels _ (isShape σ fit)).isSharp (F.isBox levels _ _ far)
  dim_eq far _ _ E := by
    rw [F.dim_eq _ _ E far, E.entropy_prod]
    simp only [sum_radii]
    simp [Elements.entropy, map_ofNat]; ring
  flat far far' mem bound _ _ E := E.forall_pair.2 fun m z h =>
    ⟨_, F.flat_mem _ _ far E (fun k => le (mem k)) ((levels.small_const _).mono bound) far' h, by simp,
      entryHom_leftMap E (fun i j => (mild_const _).mono fun k => norm_realMatrix_le pos (le (mem k)) (le_of_abs_le (bound k)) i j) _ _ _⟩
  misses far deep E := E.forall_pair.2 fun m z h zero => by
    have miss := F.misses_of_deep (readable fit) (isShape σ fit) far E deep
    rcases zero with e | e
    · obtain rfl : m = 0 := by simpa using e
      simp [show z = 0 by apply (miss true).graph; exact h]
    obtain rfl : z = 0 := by
      rw [← E.id_map z, E.map_congr (g := fun k => ∑ p : ι × ι, (Matrix.singleAddMonoidHom p.1 p.2).comp (Matrix.entryAddMonoidHom _ p.1 p.2))
        (f := fun k => .id (Matrix ι ι (RealDigits (M k)))) fun _ a => by simpa [Fintype.sum_prod_type] using a.matrix_eq_sum_single]
      simp only [entryHom_pair] at e
      simp only [E.sum_map, E.comp_map, e, map_zero, Finset.sum_const_zero]
    refine miss false _ h ?_
    rw [← E.inl_map]
    exact E.map_map_eq_zero (fun k a => (QuotientAddGroup.eq_zero_iff _).2 fun j l => ⟨by simp [cutAt, sum_radii, power_eq], rfl⟩) m

theorem isNested_ofFar {q : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k)
    (room : ∀ k : ℕ, 2 * log (M k) + Fintype.card (InfinitePlace B.E) * (2 * (V.β * q k)) ≤ k * B.unit) :
    (ofFar F fit pos le).IsNested q := fun x far => by
  have grow k := mul_nonneg pos (hq k)
  have sum k : ∑ w, 2 * (radii M σ k w + V.β * q k) = 2 * log (M k) + Fintype.card (InfinitePlace B.E) * (2 * (V.β * q k)) := by
    simp [mul_add, Finset.sum_add_distrib, sum_radii]
  have shape : IsShape levels (fun k => k) M fun k w => radii M σ k w + V.β * q k :=
    ⟨small_of_nonpos fun k => by have := grow k; rw [sum, sub_nonpos, le_add_iff_nonneg_right]; positivity,
      small_of_nonpos fun k => by rw [sum]; exact sub_nonpos.2 (room k)⟩
  refine ⟨_, F.isCrudeSubgroup levels (readable fit) shape far, fun deep E => E.forall_pair.2 fun m z h e => ?_,
    fun E => F.nested _ (isShape σ fit) E shape far hq (fun _ => small_of_nonpos (by simp)) fun _ _ => rfl, fun E => E.forall_pair.2 fun m z h => ?_⟩
  · obtain rfl : m = 0 := (E.fst_pair m z).symm.trans e
    exact E.pair_eq_zero.2 ⟨rfl, by apply (F.misses_of_deep (readable fit) shape far E deep true).graph; exact h⟩
  refine ⟨E.pair m (leftMap E (fun k => realMatrix V (.central (-q k))) z), ?_, (E.fst_pair ..).trans (E.fst_pair ..).symm,
    entryHom_leftMap E (fun i j => (mild_const _).mono fun k => norm_realMatrix_le pos (R := 0) (by simp) (by simpa using hq k) i j) _ _ _⟩
  convert F.scale_mem (readable fit) (isShape σ fit) shape far E (a := fun _ => 1) (sized_of_le fun k _ w => by simpa using grow k) h using 2
  · exact (E.id_map m).symm.trans (DFunLike.congr_fun (E.map_congr (by simp)) m)
  · simp [realMatrix, V.real_one]

end FontaineMazurTheory.Local.Infinity.Family
