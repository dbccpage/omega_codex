import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers
import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.MaassForms.RichFields.Subfield
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Lattice

noncomputable section

namespace SteinbergRankThree.Flags
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι] {F F' : SubField Ω} {f f' : Ω.Sub ι → ℝ} {N N' Y Z : Ω.Sub ι} {σ τ : ℝ} {U : Set Site}

omit [Complete Ω] in
theorem integrable_rk {X : ℝ → Ω.Sub ι} (x : Monotone X) (a b) : IntervalIntegrable (fun τ => rk (X τ)) volume a b :=
  (rk_strictMono.monotone.comp x).intervalIntegrable

theorem integrable {X Y : ℝ → Ω.Sub ι} (x : Monotone X) (y : Monotone Y) (a b) : IntervalIntegrable (fun τ => exc (X τ) (Y τ)) volume a b :=
  (integrable_rk (x.sup y) a b).sub (integrable_rk y a b)

structure IsWeight (F : SubField Ω) (f : Ω.Sub ι → ℝ) : Prop where
  bot : f ⊥ = 0
  le_add {Y Z : Ω.Sub ι} : F Y → F Z → f Y ≤ f Z + exc Y Z
  sup_add_inf {Y Z : Ω.Sub ι} : F Y → F Z → f (Y ⊔ Z) + f (Y ⊓ Z) ≤ f Y + f Z

def flag (F : SubField Ω) (f : Ω.Sub ι → ℝ) (N : Ω.Sub ι) (τ : ℝ) : Ω.Sub ι := greatestMax (fun Y => F Y ∧ Y ≤ N) fun Y => τ * rk Y - f Y

theorem flag_le : flag F f N τ ≤ N := iSup_le fun Y => Y.2.mem.2

namespace IsWeight
variable (h : IsWeight F f)
include h

theorem mono (y : F Y) (z : F Z) (l : Y ≤ Z) : f Y ≤ f Z := by simpa [excess_eq_zero₂.2 l] using h.le_add y z
theorem nonneg (y : F Y) : 0 ≤ f Y := h.bot ▸ h.mono (Class.bot _) y bot_le
theorem le_rk (y : F Y) : f Y ≤ rk Y := by simpa [h.bot] using h.le_add y (Class.bot _)
theorem sup_le (y : F Y) (z : F Z) : f (Y ⊔ Z) ≤ f Y + f Z := by linarith [h.sup_add_inf y z, h.nonneg (Class.inf _ y z)]

theorem continuousOn : ContinuousOn f {Y | F Y} :=
  (LipschitzOnWith.of_le_add fun Y y Z z => by grw [h.le_add y z, excess_le_dist₂]).continuousOn

theorem supermodular (N τ) : Supermodular (fun Y => F Y ∧ Y ≤ N) fun Y => τ * rk Y - f Y where
  nonempty := ⟨⊥, Class.bot _, bot_le⟩
  sup y z := ⟨Class.sup _ y.1 z.1, _root_.sup_le y.2 z.2⟩
  inf y z := ⟨Class.inf _ y.1 z.1, inf_le_left.trans y.2⟩
  add_le {Y Z} y z := by linear_combination h.sup_add_inf y.1 z.1 - τ * rk_sup_add_inf Y Z
  closed c := (((continuous_rk.const_mul τ).continuousOn.sub h.continuousOn).mono Set.inter_subset_left).preimage_isClosed_of_isClosed
    (IsClosed.inter (s₁ := {Y | F Y}) (F.closed ..) isClosed_Iic) isClosed_Ici
  bounded := ⟨|τ| * rk N, fun Y y => by 
    linarith [h.nonneg y.1, mul_le_mul (le_abs_self τ) (rk_mono y.2) (rk_nonneg Y) (abs_nonneg τ)]⟩

theorem mem (N τ) : F (flag F f N τ) := (h.supermodular N τ).greatest.mem.1

theorem max (y : F Y) (l : Y ≤ N) (τ) : τ * rk Y - f Y ≤ τ * rk (flag F f N τ) - f (flag F f N τ) := (h.supermodular N τ).greatest.le ⟨y, l⟩

theorem le_flag (y : F Y) (l : Y ≤ N) (m : τ * rk (flag F f N τ) - f (flag F f N τ) ≤ τ * rk Y - f Y) : Y ≤ flag F f N τ :=
  ((h.supermodular N τ).greatest.of_le ⟨y, l⟩ m).le_greatestMax

theorem mul_excess_flag_le_sub (y : F Y) (l : Y ≤ N) (τ) : τ * exc Y (flag F f N τ) ≤ f (Y ⊔ flag F f N τ) - f (flag F f N τ) := by
  rw [exc]; linarith [h.max (Class.sup _ y (h.mem N τ)) (_root_.sup_le l flag_le) τ]

theorem mul_excess_flag_le (y : F Y) (l : Y ≤ N) (τ) : τ * exc Y (flag F f N τ) ≤ f Y := by linarith [h.mul_excess_flag_le_sub y l τ, h.sup_le y (h.mem N τ)]

theorem sub_le_mul_excess (y : F Y) (N τ) : f (flag F f N τ ⊔ Y) - f Y ≤ τ * exc (flag F f N τ) Y := by
  rw [excess_eq_rank_sub_rank_inf₂]; linarith [h.max (Class.inf _ (h.mem N τ) y) (inf_le_left.trans flag_le) τ, h.sup_add_inf (h.mem N τ) y]

theorem le_flag_of_sub_le (y : F Y) (l : Y ≤ N) (m : f (Y ⊔ flag F f N τ) - f (flag F f N τ) ≤ τ * exc Y (flag F f N τ)) : Y ≤ flag F f N τ :=
  le_sup_left.trans (h.le_flag (Class.sup _ y (h.mem N τ)) (_root_.sup_le l flag_le) (by rw [exc] at m; linarith))

theorem le_flag_of_le (y : F Y) (l : Y ≤ N) (t : 0 ≤ τ) (m : f (Y ⊔ flag F f N τ) ≤ f (flag F f N τ)) : Y ≤ flag F f N τ :=
  h.le_flag_of_sub_le y l ((sub_nonpos.2 m).trans (mul_nonneg t (exc_nonneg ..)))

theorem flag_le_flag (h' : IsWeight F f') (n : N ≤ N') (t : σ ≤ τ) (i : ∀ Y Z, F Y → F Z → Y ≤ Z → Z ≤ N' → f' Z - f' Y ≤ f Z - f Y) :
    flag F f N σ ≤ flag F f' N' τ :=
  have y := h.mem N σ
  have z := h'.mem N' τ
  h'.le_flag_of_sub_le y (flag_le.trans n) <| (i _ _ z (Class.sup _ y z) le_sup_right (_root_.sup_le (flag_le.trans n) flag_le)).trans <|
    (h.sub_le_mul_excess z N σ).trans (mul_le_mul_of_nonneg_right t (exc_nonneg ..))

theorem flag_mono (n : N ≤ N') (t : σ ≤ τ) : flag F f N σ ≤ flag F f N' τ := h.flag_le_flag h n t (by intros; rfl)

theorem monotone (N) : Monotone (flag F f N) := fun _ _ => h.flag_mono le_rfl

theorem of_one_le (n : F N) (t : 1 ≤ τ) : flag F f N τ = N := flag_le.antisymm <| h.le_flag n le_rfl <| by
  nlinarith [h.le_add n (h.mem N τ), excess_of_ge₂ (flag_le (F := F) (f := f) (N := N) (τ := τ)), exc_nonneg N (flag F f N τ)]

theorem of_neg (t : τ < 0) : flag F f N τ = ⊥ := by
  have m := h.max (N := N) (Class.bot _) bot_le τ
  rw [h.bot, rk_bot] at m
  exact (eq_of_le_of_rk_le bot_le (by rw [rk_bot]; nlinarith [h.nonneg (h.mem N τ)])).symm

theorem tendsto (N τ) : Tendsto (flag F f N) (𝓝[≥] τ) (𝓝 (flag F f N τ)) := by
  have t : Tendsto (flag F f N) (𝓝[>] τ) (𝓝 (⨅ σ : Set.Ioi τ, flag F f N σ)) := tendsto_iInf_of_eventually
    (fun σ => mem_of_superset (Ioo_mem_nhdsGT σ.2) fun _ m => h.monotone N m.2.le) (eventually_nhdsWithin_of_forall fun σ m => iInf_le_of_le ⟨σ, m⟩ le_rfl)
  have m : F _ := (F.closed ι).mem_of_tendsto t (.of_forall (h.mem N))
  have i := tendsto_id.mono_left (nhdsWithin_le_nhds (a := τ) (s := Set.Ioi τ))
  have k := le_of_tendsto_of_tendsto' ((i.mul_const _).sub_const _) ((i.mul ((continuous_rk.tendsto _).comp t)).sub
    ((h.continuousOn _ m).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t, .of_forall (h.mem N)⟩))) (h.max (h.mem N τ) flag_le)
  rw [(h.le_flag m (le_of_tendsto' t fun _ => flag_le) k).antisymm (le_iInf fun σ => h.monotone N σ.2.le)] at t
  exact continuousWithinAt_Ioi_iff_Ici.1 t

theorem le_flag_of_forall (l : ∀ σ > τ, Y ≤ flag F f N σ) : Y ≤ flag F f N τ :=
  ge_of_tendsto (continuousWithinAt_Ioi_iff_Ici.2 (h.tendsto N τ)) (eventually_nhdsWithin_of_forall l)

theorem on (u : U.Countable) (n : On U N) (k : ∀ g : Equiv.Perm Site, (∀ s ∈ U, g s = s) → ∀ Y, F Y → f (perm g Y) = f Y) (τ) :
    On U (flag F f N τ) := (h.supermodular N τ).on_greatestMax u fun g fix Y y =>
  ⟨⟨F.perm_mem g y.1, On.fixed n fix ▸ (perm g).mono y.2⟩, by simp [k g fix Y y.1]⟩

theorem integral_rk_eq (N a b) :
    ∫ τ in a..b, rk (flag F f N τ) = (b * rk (flag F f N b) - f (flag F f N b)) - (a * rk (flag F f N a) - f (flag F f N a)) := by
  wlog l : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (le_of_not_ge l), neg_sub]
  have i := integrable_rk (h.monotone N)
  let D t := (∫ τ in a..t, rk (flag F f N τ)) - (t * rk (flag F f N t) - f (flag F f N t))
  have k s t (l : s ≤ t) : |D s - D t| ≤ (t - s) * (-rk (flag F f N s) - -rk (flag F f N t)) := by
    have lo := intervalIntegral.integral_mono_on l intervalIntegrable_const (i s t) fun τ m => rk_mono (h.monotone N m.1)
    have hi := intervalIntegral.integral_mono_on l (i s t) intervalIntegrable_const fun τ m => rk_mono (h.monotone N m.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at lo hi
    simp only [D, abs_le]
    constructor <;> linarith [intervalIntegral.integral_add_adjacent_intervals (i a s) (i s t), h.max (h.mem N s) flag_le t, h.max (h.mem N t) flag_le s]
  have p := Nullstellensatz.Shadow.le_of_second_order (fun s t l => (le_abs_self _).trans (k s t l)) l
  have q := Nullstellensatz.Shadow.le_of_second_order (D := fun t => -D t) (fun s t l => le_trans (by linarith [neg_le_abs (D s - D t)]) (k s t l)) l
  simp only [D, intervalIntegral.integral_same] at p q; linarith

theorem flag_zero (N) : f (flag F f N 0) = 0 := (h.nonneg (h.mem N 0)).antisymm' (by simpa [h.bot] using h.max (N := N) (Class.bot _) bot_le 0)

theorem integral_rk (n : F N) : ∫ τ in 0..1, rk (flag F f N τ) = rk N - f N := by simp [h.integral_rk_eq, h.flag_zero, h.of_one_le n]

theorem integral_excess_flag_eq (n : F N) : ∫ τ in 0..1, exc N (flag F f N τ) = f N := by
  simp [fun τ => excess_of_ge₂ (flag_le : flag F f N τ ≤ N), intervalIntegral.integral_sub intervalIntegrable_const (integrable_rk (h.monotone N) 0 1), h.integral_rk n]

theorem integral_excess_le (y : F Y) (l : Y ≤ N) : ∫ τ in 0..1, exc Y (flag F f N τ) ≤ f Y := h.integral_excess_flag_eq y ▸
  intervalIntegral.integral_mono zero_le_one (integrable monotone_const (h.monotone N) 0 1) (integrable monotone_const (h.monotone Y) 0 1)
    fun _ => excess_mono₃ le_rfl (h.flag_mono l le_rfl)

end IsWeight
end SteinbergRankThree.Flags
