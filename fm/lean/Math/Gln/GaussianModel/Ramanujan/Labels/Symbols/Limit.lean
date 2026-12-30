import Gln.GaussianModel.Ramanujan.Labels.Symbols.OneStage
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations Maass MeasureTheory Filter Topology symmDiff Pointwise
open GaussianFoundations.Laurent (Op)

variable {L : Lin} [Tensor L] {Γ Ω : Type} [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω] {μ : Measure Ω}

abbrev late : Filter ℕ := hyperfilter ℕ

theorem tendsto_error : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) late (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

variable (L) in
theorem exists_opLim : ∃ f : (ℕ → Op L) →+* Op (FieldUltrapower (hyperfilter ℕ) L), ∀ x, Tendsto (fun n => ‖x n‖) late (𝓝 ‖f x‖) := by
  let f : (ℕ → L.Map Unit Unit) →+* (FieldUltrapower (hyperfilter ℕ) L).Map Unit Unit := .mk'
    ⟨⟨fun x => ultralimitMap (hyperfilter ℕ) x, by simpa [Pi.one_def] using ultralimitMap_ofMat (𝒰 := hyperfilter ℕ) (K := fun _ => L) (1 : Mat Unit Unit)⟩,
      fun x y => ultralimitMap_comp y x⟩ fun a b => by
    have e {K : Lin} (a b : K.Map Unit Unit) : a + b = (Lin.Map.ofMat (.fst + .snd)).comp ((a.prod b).comp (.ofMat (.pair 1 1))) := by ext; simp
    have : ultralimitMap (hyperfilter ℕ) (fun n => (a n).prod (b n)) = (ultralimitMap _ a).prod (ultralimitMap _ b) :=
      Lin.Map.graph_injective (by rw [← ultralimit_graph]; simp [Lin.Map.graph_prod])
    simp [Pi.add_def, e, this]
  refine ⟨(opEquiv _).symm.toRingHom.comp (f.comp ((opEquiv L).toRingHom.compLeft ℕ)), fun x => ?_⟩
  simp only [← rk_opEquiv]
  convert tendsto_rk_ultralimit (𝒰 := hyperfilter ℕ) (X := fun n => (opEquiv L (x n)).range) using 3
  simp [f]; rfl

variable (L Γ μ) in
structure Tower where
  T : ℕ → Finset Γ
  D : ℕ → Finset (Set Ω)
  S (n : ℕ) : Stage L μ (T n) (D n) (1 / (n + 1))
  mem (γ) : ∀ᶠ n in late, γ ∈ T n
  dense {C} : MeasurableSet C → ∃ C' : ℕ → Set Ω, (∀ n, MeasurableSet (C' n) ∧ C' n ∈ D n) ∧ Tendsto (fun n => μ.real (C ∆ C' n)) late (𝓝 0)

namespace Tower

variable (W : Tower L Γ μ)

abbrev P : Type := ∀ n, (W.S n).R

abbrev rank (n : ℕ) : RankFn (W.S n).R := (opRank L).comap (W.S n).op

abbrev R : Type := RingLim late W.rank

abbrev lim : W.P →+* W.R := RingLim.mk ..

theorem regular (x : W.R) : ∃ y, x * y * x = x := by
  obtain ⟨x, rfl⟩ := RingLim.mk_surjective _ _ x
  choose y e using fun n => (W.S n).regular (x n)
  exact ⟨W.lim y, congrArg W.lim (funext e)⟩

def op : W.R →+* Op (FieldUltrapower (hyperfilter ℕ) L) :=
  RingLim.lift ((exists_opLim L).choose.comp (RingHom.pi fun n => (W.S n).op.comp (Pi.evalRingHom _ n))) fun x h =>
    (@norm_eq_zero _ (@NormedAddCommGroup.toNormedAddGroup _ Op.normed) _).1 (tendsto_nhds_unique ((exists_opLim L).choose_spec _) (by simpa using h))

theorem tendsto_norm (x : W.P) : Tendsto (fun n => ‖(W.S n).op (x n)‖) late (𝓝 ‖W.op (W.lim x)‖) := by
  rw [op, RingLim.lift_mk, RingHom.comp_apply]; exact (exists_opLim L).choose_spec _

theorem eq_zero {x : W.R} (h : ‖W.op x‖ ≤ 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := RingLim.mk_surjective _ _ x
  exact RingLim.mk_eq_zero.2 (by simpa [h.antisymm (rk_nonneg _)] using W.tendsto_norm x)

def state (x : W.P) (n : ℕ) : SimpleFunc Ω (W.S n).A := .const Ω ((W.S n).Φ (x n)) * (W.S n).b

variable [IsProbabilityMeasure μ]

abbrev A : Type := Random μ late fun n => (W.S n).ν

def Φ : W.P →+* W.A := (Random.mk ..).comp <| RingHom.pi fun n =>
  (RingHom.mk' ⟨⟨SimpleFunc.const Ω, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl).comp ((W.S n).Φ.comp (Pi.evalRingHom _ n))

def b : W.A := Random.mk _ _ _ fun n => (W.S n).b

def c (γ : Γ) : W.A := Random.mk _ _ _ fun n => (W.S n).c γ

theorem mk_state (x : W.P) : Random.mk _ _ _ (W.state x) = W.Φ x * W.b := rfl

def Same (v w : W.A) : Prop := ∀ᶠ x in killing late W.rank, W.Φ x * v = W.Φ x * w

variable {W} {u v w : W.A} {C C' : Set Ω}

theorem Same.symm (h : W.Same v w) : W.Same w v := h.mono fun _ => .symm

theorem Same.trans (h : W.Same u v) (k : W.Same v w) : W.Same u w := EventuallyEq.trans h k

theorem Same.left (h : W.Same v w) (y : W.P) : W.Same (W.Φ y * v) (W.Φ y * w) := by
  simpa only [Same, map_mul, mul_assoc] using (tendsto_killing y).eventually h

theorem Same.right (h : W.Same v w) (u : W.A) : W.Same (v * u) (w * u) := h.mono fun _ e => by simp only [← mul_assoc, e]

theorem same_mk {v w : ∀ n, SimpleFunc Ω (W.S n).A} {δ : ℕ → ℝ} (lim : Tendsto δ late (𝓝 0))
    (h : ∀ᶠ n : ℕ in late, ∃ y, ‖(W.S n).op y‖ ≤ 1 / (n + 1) ∧ ∫ ω, (W.S n).ν ((W.S n).Φ (1 - y) * (v n ω - w n ω)) ∂μ ≤ δ n) :
    W.Same (Random.mk _ _ _ v) (Random.mk _ _ _ w) := by
  obtain ⟨y, h⟩ := skolem.1 h
  have e : W.Φ (1 - y) * (Random.mk _ _ _ v - Random.mk _ _ _ w) = 0 :=
    RingLim.mk_eq_zero.2 (squeeze_zero' (by simp) (h.mono fun _ h => h.2) lim)
  filter_upwards [eventually_kills (ν := W.rank) (y := y) (RingLim.mk_eq_zero.2
    (squeeze_zero' (.of_forall fun _ => RankFn.nonneg ..) (h.mono fun _ h => by simpa using h.1) tendsto_error))] with x k
  rw [← sub_eq_zero, ← mul_sub, show x = x * (1 - y) by simp [mul_sub, k], map_mul, mul_assoc, e, mul_zero]

theorem norm_le {x : W.P} (m : MeasurableSet C) (h : W.Same (W.Φ x * W.b) (W.b * .colour C)) : ‖W.op (W.lim x)‖ ≤ μ.real C := by
  obtain ⟨z, one, e⟩ := ((frequently_killing fun n => (W.S n).regular).and_eventually h).exists
  rw [← mul_assoc, ← map_mul, ← mul_assoc, ← mk_state, ← mk_state, Random.colour, ← map_mul] at e
  have := ((RingLim.mk_eq_mk.1 e).const_add (μ.real C)).add tendsto_error
  rw [add_zero, add_zero] at this
  rw [show W.lim x = W.lim (z * x) by rw [map_mul, one, one_mul]]
  refine le_of_tendsto_of_tendsto' (W.tendsto_norm (z * x)) this fun n => ?_
  have a : _ ≤ (W.S n).ν.mean μ (W.state (z * x) n) + _ := (W.S n).norm_le ((z * x) n)
  have b := (W.S n).integral_le (v := ⇑(W.state z n * SimpleFunc.restrict (β := (W.S n).A) 1 C)) m (fun ω i => by simp [m, i, state, RankFn.mul_le_right]) fun ω i => by simp [m, i]
  rw [← RankFn.mean_apply] at b; rw [Pi.mul_apply (W.state z)]
  linarith [((W.S n).ν.mean μ).le_add_sub (W.state (z * x) n) (W.state z n * SimpleFunc.restrict 1 C)]

theorem lim_eq {x y : W.P} (h : W.Same (W.Φ x * W.b) (W.Φ y * W.b)) : W.lim x = W.lim y := by
  rw [← sub_eq_zero, ← map_sub]
  refine W.eq_zero ((norm_le .empty (h.mono fun z e => ?_)).trans (by simp))
  rw [map_sub, sub_mul, mul_sub, e]; simp

variable (W) in
theorem exists_colour (C : Set Ω) : ∃ x, MeasurableSet C → W.Same (W.Φ x * W.b) (W.b * .colour C) := by
  by_cases m : MeasurableSet C; swap; · simp [m]
  obtain ⟨C', h, lim⟩ := W.dense m
  choose x hx using fun n => (W.S n).colour_near m (h n).1 (h n).2
  refine ⟨x, fun _ => ?_⟩
  rw [← (Random.commute_colour ..).eq]
  have := same_mk (v := W.state x) (w := (fun _ => SimpleFunc.restrict 1 C) * fun n => (W.S n).b) lim (.of_forall hx)
  rwa [map_mul] at this

variable (W) in
def e (C : Set Ω) : W.P := (W.exists_colour C).choose

theorem same_e (m : MeasurableSet C) : W.Same (W.Φ (W.e C) * W.b) (W.b * .colour C) := (W.exists_colour C).choose_spec m

theorem e_univ : W.lim (W.e .univ) = 1 := lim_eq (y := 1) (by simpa using same_e (W := W) .univ)

theorem e_inter (m : MeasurableSet C) (m' : MeasurableSet C') : W.lim (W.e (C ∩ C')) = W.lim (W.e C * W.e C') := by
  refine lim_eq ((same_e (m.inter m')).trans (.symm ?_))
  have := (same_e (W := W) m).right (.colour C')
  simp only [Random.colour_inter m m', map_mul, mul_assoc] at this ⊢
  exact ((same_e m').left _).trans this

theorem e_union (m : MeasurableSet C) (m' : MeasurableSet C') (d : Disjoint C C') : W.lim (W.e (C ∪ C')) = W.lim (W.e C + W.e C') := lim_eq <| by
  filter_upwards [same_e m, same_e m', same_e (m.union m')] with x h k l
  simp only [map_add, add_mul, mul_add, h, k, l, Random.colour_union m m' d]

theorem norm_e (m : MeasurableSet C) : ‖W.op (W.lim (W.e C))‖ = μ.real C := by
  have := (opRank _).add_le (W.op (W.lim (W.e C))) (W.op (W.lim (W.e Cᶜ)))
  rw [← map_add, ← map_add, ← e_union m m.compl disjoint_compl_right, Set.union_compl_self, e_univ, map_one, opRank_one, opRank_apply, opRank_apply] at this
  linarith [norm_le m (same_e (W := W) m), norm_le m.compl (same_e (W := W) m.compl), probReal_add_probReal_compl (μ := μ) m]

variable (W) in
def ρ : Γ →* W.R where
  toFun γ := W.lim fun n => (W.S n).ρ γ
  map_one' := congrArg W.lim (funext fun n => (W.S n).ρ_one)
  map_mul' γ δ := lim_eq (y := fun n => (W.S n).ρ γ * (W.S n).ρ δ) <| same_mk (v := W.state _) (w := W.state _) tendsto_error <| by
    filter_upwards [W.mem γ, W.mem δ, W.mem (γ * δ)] with n a b c using (W.S n).ρ_mul γ a δ b c

variable [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω μ]

theorem same_ρ (γ : Γ) : W.Same ((W.Φ fun n => (W.S n).ρ γ) * W.b) (Random.pull γ W.b * W.c γ) :=
  same_mk (v := W.state _) (w := fun n => (W.S n).b.comp _ (measurable_const_smul γ) * (W.S n).c γ) tendsto_error
    ((W.mem γ).mono fun n => (W.S n).move γ)

theorem Same.pull (h : W.Same v w) (γ : Γ) : W.Same (Random.pull γ v) (Random.pull γ w) := h.mono fun x e => by
  rw [← show Random.pull γ (W.Φ x) = W.Φ x from rfl, ← map_mul, e, map_mul]

theorem e_smul (γ : Γ) (m : MeasurableSet C) : W.lim (W.e (γ • C)) * W.ρ γ = W.ρ γ * W.lim (W.e C) := by
  refine lim_eq (x := W.e _ * fun n => (W.S n).ρ γ) (y := (fun n => (W.S n).ρ γ) * W.e C) ?_
  have a := ((same_e (W := W) (m.const_smul γ)).pull γ).right (W.c γ)
  have b := (same_ρ (W := W) γ).right (.colour C)
  rw [map_mul, map_mul, Random.pull_colour γ (m.const_smul γ), Set.preimage_smul, inv_smul_smul] at a
  simp only [map_mul, mul_assoc, (Random.commute_colour C (W.c γ)).eq] at a b ⊢
  exact (((same_ρ γ).left _).trans a).trans (((same_e m).left _).trans b).symm

end Tower

end RamanujanBound.Labels
