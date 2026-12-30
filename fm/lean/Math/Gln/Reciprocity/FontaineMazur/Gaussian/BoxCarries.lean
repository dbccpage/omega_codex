import Gln.Reciprocity.FontaineMazur.Gaussian.ProfileDigitReading
import Gln.ForMathlib.Entropy.Bounds

noncomputable section

open Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP DigitProfile FiltrationCone
  LatticeBox HeightUpperBound FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {D : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
  {V V' V'' : Vec} {z z' : ℝ} {p : ℕ} {A B : Index → ℕ}
  {E E' : ∀ i : Index, SampleSpace → Fin i.m → ZMod (A i)}

theorem entropy_le_of_abs_le {κ : Type} [Fintype κ] {Y : SampleSpace → κ → ℤ} (hY : IsLocal Y) {s : ℝ}
    (hs : 1 ≤ s) (le : ∀ o k, |(Y o k : ℝ)| ≤ s) : entropy Y ≤ Fintype.card κ * (Real.log s + 4) := by
  obtain ⟨I, f, rfl⟩ := hY.exists_eq_comp_pattern
  refine (uniform_pattern I).entropy_le_of_expect_sq_le hs fun k =>
    Finset.expect_le Finset.univ_nonempty fun x _ => ?_
  obtain ⟨o, rfl⟩ := (uniform_pattern I).surjective x
  exact sq_le_sq.2 ((le o k).trans (le_abs_self s))

theorem Near.of_le {c : Index → ℝ} (small : Tendsto c stages (𝓝 0)) (h : ∀ᶠ i in stages,
    IsLocal (V i) ∧ IsLocal (V' i) ∧ entropy (V i - V' i) / (i.m * i.N) ≤ c i) : Near V V' :=
  ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2.1, squeeze_zero'
    (h.mono fun _ h => div_nonneg (entropy_nonneg (h.1.sub h.2.1)) (by positivity))
    (h.mono fun _ h => h.2.2) small⟩

theorem Near.symm (h : Near V V') : Near V' V := ⟨h.right, h.left, h.small.congr fun i => by
  rw [← neg_sub (V' i), ← entropy_comp_injective (X := V' i - V i) neg_injective]; rfl⟩

theorem Near.trans (h : Near V V') (h' : Near V' V'') : Near V V'' := by
  refine .of_le (by simpa only [add_zero] using h.small.add h'.small) ?_
  filter_upwards [h.left, h.right, h'.right] with i h₁ h₂ h₃
  refine ⟨h₁, h₃, ?_⟩
  rw [← add_div, ← sub_add_sub_cancel (V i) (V' i) (V'' i)]
  gcongr
  exact (entropy_le_of_factorsThrough ((h₁.sub h₂).prodMk (h₂.sub h₃))
    (Function.FactorsThrough.comp_left .rfl fun x => x.1 + x.2)).trans
    (entropy_pair_le (h₁.sub h₂) (h₂.sub h₃))

theorem Near.limit_eq (h : Near V V') {x y : Index → X} (C : ℝ) (le : ∀ i, IsLocal (V i) →
    IsLocal (V' i) → dist (x i) (y i) ≤ C * √(entropy (V i - V' i))) : limit x = limit y := by
  refine limit_congr ?_ (by simpa only [mul_zero] using h.small.const_mul (C ^ 2))
  filter_upwards [h.left, h.right] with i h₁ h₂
  have := i.N_pos
  have := i.m_pos
  refine (pow_le_pow_left₀ dist_nonneg (le i h₁ h₂) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (entropy_nonneg (h₁.sub h₂))]
  field_simp

theorem Near.zeta_eq (h : Near V V') (ha : Under D a) : zeta X V a = zeta X V' a := by
  obtain ⟨C, le⟩ := ha.exists_le_smul_one
  refine h.limit_eq (4 * C) fun i h₁ h₂ => ?_
  refine (X.dist_digitPoint_le_mul_sqrt_entropy (h₁.comp (piIntCastHom _ F)) (h₂.comp (piIntCastHom _ F))
    fun _ => le _ i.N_pos).trans ?_
  gcongr
  refine entropy_le_of_factorsThrough (h₁.sub h₂) fun o o' e => ?_
  simpa using congrArg (piIntCastHom _ F) e

theorem Near.information_eq (h : Near V V') : information X V = information X V' :=
  h.limit_eq 2 fun _ h₁ h₂ => dist_info_le_of_factorsThrough h₁ h₂ (h₁.sub h₂)
    (fun _ _ e => by simpa using congrArg (fun x => x.1 + x.2) e)
    fun _ _ e => by simpa using congrArg (fun x => x.2 - x.1) e

theorem near_box (pos : ∀ i, 0 < A i) {g : Index → ℝ} (nonneg : ∀ i, 0 ≤ g i)
    (small : Tendsto (fun i => g i / i.N) stages (𝓝 0)) (h : ∀ᶠ i in stages, IsLocal (V i) ∧
      cubeMod (A i) ∘ V i = E i ∧ ∀ o k, |(V i o k : ℝ)| ≤ 2 * (A i * Real.exp (g i))) :
    Near V (box E) := by
  refine .of_le (by
    simpa only [add_zero] using small.add
      ((tendsto_const_div_atTop_nhds_zero_nat (Real.log 3 + 4)).comp tendsto_N)) ?_
  filter_upwards [h] with i ⟨loc, eq, le⟩
  have : NeZero (A i) := ⟨(pos i).ne'⟩
  have one := Real.one_le_exp (nonneg i)
  have hA : (0 : ℝ) < A i := mod_cast pos i
  let K := boxDiv (Pi.basisFun ℤ (Fin i.m)) (A i) ∘ V i
  have sub : V i - box E i = A i • K := by
    rw [box, ← eq, leastResidue_eq, sub_eq_iff_eq_add', boxRep_add_smul_boxDiv_comp]
  have bound := entropy_le_of_abs_le (Y := K) (loc.comp _) (s := 3 * Real.exp (g i)) (by linarith)
    fun o k => by
      have e : (V i o k - leastResidue (E i o) k : ℝ) = A i * K o k := by
        exact_mod_cast congrFun₂ sub o k
      have := abs_sub (V i o k : ℝ) (leastResidue (E i o) k)
      rw [e, abs_mul, Nat.abs_cast] at this
      exact le_of_mul_le_mul_left (by nlinarith [le o k, abs_leastResidue_le (E i o) k]) hA
  rw [Real.log_mul three_ne_zero (Real.exp_ne_zero _), Real.log_exp, Fintype.card_fin] at bound
  refine ⟨loc, (eq ▸ loc.comp _ : IsLocal (E i)).comp _, ?_⟩
  have := i.N_pos
  have := i.m_pos
  rw [sub, div_le_iff₀ (by positivity)]
  refine ((entropy_le_of_factorsThrough (X := K) (loc.comp _)
    (Function.FactorsThrough.comp_left .rfl (A i • ·))).trans bound).trans_eq ?_
  simp only [Function.comp_apply]
  field_simp
  ring

theorem near_box_of_abs_le (pos : ∀ i, 0 < A i) (h : ∀ᶠ i in stages, IsLocal (V i) ∧
    cubeMod (A i) ∘ V i = E i ∧ ∀ o k, |(V i o k : ℝ)| ≤ 2 * A i) : Near V (box E) :=
  near_box pos (g := fun _ => 0) (fun _ => le_rfl) (by simp) (by simpa using h)

theorem tendsto_floor_mul_div (hz : 0 ≤ z) : Tendsto (fun i : Index => (⌊z * i.N⌋₊ / i.N : ℝ)) stages (𝓝 z) :=
  (tendsto_nat_floor_mul_div_atTop hz).comp (tendsto_natCast_atTop_atTop.comp tendsto_N)

theorem isSide_pow (hp : p.Prime) (hz : 0 ≤ z) : IsSide z fun i => p ^ ⌊z / Real.log p * i.N⌋₊ := by
  have pos : 0 < Real.log p := Real.log_pos (mod_cast hp.one_lt)
  have := (tendsto_floor_mul_div (div_nonneg hz pos.le)).mul_const (Real.log p)
  rw [div_mul_cancel₀ _ pos.ne'] at this
  exact ⟨fun _ => pow_pos hp.pos _, this.congr fun i => by rw [Nat.cast_pow, Real.log_pow]; ring⟩

theorem IsSide.mul (hA : IsSide z A) (hB : IsSide z' B) : IsSide (z + z') fun i => A i * B i :=
  ⟨fun i => mul_pos (hA.pos i) (hB.pos i), (hA.tendsto.add hB.tendsto).congr fun i => by
    rw [Nat.cast_mul, Real.log_mul (mod_cast (hA.pos i).ne') (mod_cast (hB.pos i).ne'), add_div]⟩

theorem exists_uniform_cube {q : ℕ} (pos : 0 < q) (m : ℕ) : ∃ E : SampleSpace → Fin m → ZMod q, Uniform E :=
  have : NeZero q := ⟨pos.ne'⟩
  ((isLocal_pattern ∅).exists_uniform_independent _).imp fun _ => And.left

theorem IsSide.hasSize_of_uniformMod (hA : IsSide z A) (h : ∀ᶠ i in stages,
    UniformMod (Pi.basisFun ℤ _) (A i) (V i) ∧ ∀ o k, |(V i o k : ℝ)| ≤ A i) : HasSize z V := by
  have (i : Index) : ∃ E, Uniform E ∧ (Uniform (cubeMod (A i) ∘ V i) → cubeMod (A i) ∘ V i = E) := by
    by_cases u : Uniform (cubeMod (A i) ∘ V i)
    · exact ⟨_, u, fun _ => rfl⟩
    · exact (exists_uniform_cube (hA.pos i) i.m).imp fun _ hE => ⟨hE, fun h => (u h).elim⟩
  choose E hE eq using this
  exact ⟨A, hA, E, hE, near_box_of_abs_le hA.pos (h.mono fun i h => ⟨h.1.isLocal, eq i h.1.uniform,
    fun o k => by linarith [h.2 o k, (A i).cast_nonneg (α := ℝ)]⟩)⟩

theorem IsSide.hasSize (hA : IsSide z A) (hE : ∀ i, Uniform (E i)) : HasSize z (box E) :=
  hA.hasSize_of_uniformMod <| .of_forall fun i => have : NeZero (A i) := ⟨(hA.pos i).ne'⟩
    ⟨uniformMod_leastResidue dvd_rfl (hE i), fun _ _ => abs_leastResidue_le ..⟩

theorem exists_hasSize (hz : 0 ≤ z) : ∃ V, HasSize z V := by
  have side := isSide_pow Nat.prime_two hz
  choose E hE using fun i => exists_uniform_cube (side.pos i) i.m
  exact ⟨_, side.hasSize hE⟩

theorem HasSize.nonneg (h : HasSize z V) : 0 ≤ z :=
  ge_of_tendsto' h.choose_spec.1.tendsto fun _ => by positivity

theorem exists_carry {κ : Type} [Fintype κ] {q q' : ℕ} (pos : 0 < q) (pos' : 0 < q')
    {E : SampleSpace → κ → ZMod q} (hE : Uniform E) : ∃ U : SampleSpace → κ → ℤ, IsLocal U ∧
    cubeMod q ∘ U = E ∧ Uniform (cubeMod q' ∘ U) ∧ ∀ o k, |(U o k : ℝ)| ≤ q + q' := by
  have : NeZero q := ⟨pos.ne'⟩
  have : NeZero q' := ⟨pos'.ne'⟩
  obtain ⟨R, hR, fresh⟩ := hE.isLocal.exists_uniform_independent (κ → ZMod q')
  have joint := (uniform_pair_iff.2 ⟨hE, hR, fresh.symm⟩).shear fun r => -cubeMod q (leastResidue r)
  refine ⟨_, (joint.fst.isLocal.comp leastResidue).add (hR.isLocal.comp leastResidue),
    funext fun o => by simp, ?_, fun o k => ?_⟩
  · convert (joint.swap.shear fun x => cubeMod q' (leastResidue x)).fst using 1
    exact funext fun o => by simp [add_comm]
  · simp only [Pi.add_apply, Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_leastResidue_le ..) (abs_leastResidue_le ..))

theorem IsSide.near_box (hA : IsSide z A) (hB : IsSide z B) (loc : ∀ i, IsLocal (V i))
    (eq : ∀ i, cubeMod (A i) ∘ V i = E i) (le : ∀ i o k, |(V i o k : ℝ)| ≤ A i + B i) : Near V (box E) := by
  refine Gaussian.near_box hA.pos (g := fun i => |Real.log (B i) - Real.log (A i)|) (fun _ => abs_nonneg _)
    (by simpa [← sub_div, abs_div] using (hB.tendsto.sub hA.tendsto).abs)
    (.of_forall fun i => ⟨loc i, eq i, fun o k => (le i o k).trans ?_⟩)
  have pos : (0 : ℝ) < A i := mod_cast hA.pos i
  rw [two_mul]
  refine add_le_add (le_mul_of_one_le_right pos.le (Real.one_le_exp (abs_nonneg _))) ?_
  grw [← le_abs_self, Real.exp_sub, Real.exp_log pos, Real.exp_log (mod_cast hB.pos i),
    mul_div_cancel₀ _ pos.ne']

theorem HasSize.exists_box (h : HasSize z V) (hA : IsSide z A) :
    ∃ E : ∀ i : Index, SampleSpace → Fin i.m → ZMod (A i), (∀ i, Uniform (E i)) ∧ Near V (box E) := by
  obtain ⟨B, hB, E, hE, near⟩ := h
  choose U loc eq uniform le using fun i => exists_carry (hB.pos i) (hA.pos i) (hE i)
  exact ⟨_, uniform, (near.trans (hB.near_box hA loc eq le).symm).trans
    (hA.near_box hB loc (fun _ => rfl) fun i o k => (le i o k).trans_eq (add_comm ..))⟩

theorem near_box_add (pos : ∀ i, 0 < A i) (h : ∀ i, Uniform (pair (E i) (E' i))) :
    Near (box (E + E')) (box E + box E') := by
  refine .symm <| near_box_of_abs_le pos <| .of_forall fun i => ⟨((h i).fst.isLocal.comp _).add
    ((h i).snd.isLocal.comp _), funext fun o => by simp [box], fun o k => ?_⟩
  have : NeZero (A i) := ⟨(pos i).ne'⟩
  simp only [Pi.add_apply, Int.cast_add, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (abs_leastResidue_le ..) (abs_leastResidue_le ..))

end FontaineMazurTheory.Gaussian
