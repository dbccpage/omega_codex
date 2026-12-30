import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.EveryPrimeOneIndex
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.ChangeOfColourDefs
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Adic
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Decomposition
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Shtuka.EveryPrime₂
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Real Scaling TensorProduct

variable {W : HeightedPlaceSystem} {I : Index}

theorem char_eq {ω : W.Place} {σ : GalQ} {v : AlgebraicPrime} (h : W.pri ω = σ • v) : W.char ω = v.p := by
  rw [← AlgebraicPrime.smul_p σ, ← h, Preworld.pri, AlgebraicPrime.smul_p, AlgebraicPrime.base_p (W.char_spec ω)]

section Flags
variable {Ω Ω' Ω'' : I → Type}

def pairAt {Ω : Type} (ω : W.Place) (Δ : ℝ) (y z : W.Flag Ω) : ℝ := GaussianFoundations.Flag.pair ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)

def Near (y z : ∀ i, W.Flag (Ω i)) : Prop := ∀ ε > 0, ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i)

theorem near_of_same {y z : ∀ i, W.Flag (Ω i)} (h : (W.generic I).Same y z) : Near y z := fun ε hε => by
  obtain ⟨c, h⟩ := (h ε hε).exists
  refine h.mono fun i h => le_of_eq_of_le ?_ h
  exact (congrArg₂ dist (FiniteCoverTheory.Flags.push_id (y i)) (FiniteCoverTheory.Flags.push_id (z i))).symm

structure IsAdmissibleFlagOperation (T : ∀ i, W.Flag (Ω i) → W.Flag (Ω' i)) : Prop where
  dist_le (i y z) : dist (T i y) (T i z) ≤ dist y z
  height (i y) : W.height y = 0 → W.height (T i y) = 0
  avg (i) {w : Weight} {s C} : 0 < s → w.Marks C → W.avg w s (fun v => T i (C v)) = T i (W.avg w s C)
  tame {y} : I.Tame y → I.Tame fun i => T i (y i)

theorem IsAdmissibleFlagOperation.comp {T : ∀ i, W.Flag (Ω' i) → W.Flag (Ω'' i)} {T' : ∀ i, W.Flag (Ω i) → W.Flag (Ω' i)} (h : IsAdmissibleFlagOperation T)
    (k : IsAdmissibleFlagOperation T') : IsAdmissibleFlagOperation fun i y => T i (T' i y) where
  dist_le i y z := (h.dist_le i _ _).trans (k.dist_le i y z)
  height i y e := h.height i _ (k.height i y e)
  avg i _ _ _ hs m := by rw [h.avg i hs (m.comp _), k.avg i hs m]
  tame t := h.tame (k.tame t)

theorem abs_pairAt_sub {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) (y z y' z' : W.Flag Ω) :
    |pairAt ω Δ y z - pairAt ω Δ y' z'| ≤ dist y y' * ‖z‖ + ‖y'‖ * dist z z' := by
  refine (abs_sub_le _ (pairAt ω Δ y' z) _).trans (add_le_add ((abs_pair_sub_left _ _ _).trans ?_)
    ((abs_pair_sub_right _ _ _).trans ?_)) <;> rw [System.Hom.size_flag]
  · exact mul_le_mul_of_nonneg_right (System.Hom.dist_flag_le _ _ _) (GaussianFoundations.Flag.norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left (System.Hom.dist_flag_le _ _ _) (GaussianFoundations.Flag.norm_nonneg _)

theorem pairAt_move {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) (e : Ω ≃ Ω') (y z : W.Flag Ω) :
    pairAt ω Δ (W.move e y) (W.move e z) = pairAt ω Δ y z := by
  simp only [pairAt, System.Hom.flag_move, System.pair_move]

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem Near.pairAt {y z y' z' : ∀ i, W.Flag (Ω i)} (h : Near y y') (k : Near z z') (hy : I.Normed y') (hz : I.Normed z')
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in I.𝒰, ∀ ω Δ, |pairAt ω Δ (y i) (z i) - pairAt ω Δ (y' i) (z' i)| ≤ ε * I.U i := by
  obtain ⟨a, ha⟩ := hy
  obtain ⟨b, hb⟩ := hz
  filter_upwards [h (ε / 2 / (|b| + 1)) (by positivity), k (ε / 2 / (|a| + 1)) (by positivity), k 1 one_pos, ha, hb]
    with i h k k1 ha hb ω Δ
  have r := I.sqrt_pos i
  have sy : ‖y' i‖ ≤ (|a| + 1) * √(I.U i) := ha.trans (by gcongr; linarith [le_abs_self a])
  have sz : ‖z i‖ ≤ (|b| + 1) * √(I.U i) := by
    have : ‖z i‖ ≤ dist (z i) (z' i) + ‖z' i‖ := size_triangle _ _
    nlinarith [le_abs_self b]
  refine (abs_pairAt_sub ..).trans ((add_le_add (mul_le_mul h sz (GaussianFoundations.Flag.norm_nonneg _) (by positivity))
    (mul_le_mul sy k dist_nonneg (by positivity))).trans_eq ?_)
  conv_rhs => rw [← Real.sq_sqrt (I.U_nonneg i)]
  field_simp
  ring

theorem tendsto_pairAt (ω : I → W.Place) {y z : ∀ i, W.Flag (Ω i)} (hy : I.Normed y) (hz : I.Normed z) :
    Tendsto (fun i => pairAt (ω i) 0 (y i) (z i) / I.U i) I.𝒰 (𝓝 ((W.fibre I ω 0).pairing y z)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨c, h⟩ := ((W.fibre I ω 0).pairing_spec hy hz hε).exists
  filter_upwards [h] with i h
  change |pairAt (ω i) (c * 0) (y i) (z i) / I.U i - _| < ε at h
  rwa [mul_zero] at h

omit [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] in
theorem near_clip_of_tame {y : ∀ i, W.Flag (Ω i)} (h : I.Tame y) : Near (fun i => clip (y i) (-I.U i) (I.U i)) y := fun ε hε => by
  obtain ⟨b, hb, h⟩ := h (ε / 2) (by positivity)
  filter_upwards [h, I.tendsto_sqrt.eventually_ge_atTop b] with i h le
  have r := I.sqrt_pos i
  have le : b * √(I.U i) ≤ I.U i := by nlinarith [Real.sq_sqrt (I.U_nonneg i)]
  have cap := clip_mem_Icc_const (y i) (a := -(b * √(I.U i))) (b := b * √(I.U i)) (by nlinarith)
  generalize clip (y i) (-(b * √(I.U i))) (b * √(I.U i)) = z at h cap
  have cap : z ∈ Set.Icc (GaussianFoundations.Flag.const (-I.U i)) (GaussianFoundations.Flag.const (I.U i)) :=
    ⟨(anchor_mono (neg_le_neg le)).trans cap.1, cap.2.trans (anchor_mono le)⟩
  have := dist_truncation_le (y i) z (-I.U i) (I.U i)
  rw [FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc cap] at this
  linarith [dist_triangle_right (clip (y i) (-I.U i) (I.U i)) (y i) z]

variable [HeightAverageLaws]

theorem avg_neutral {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {z : W.Flag Ω} (hs : 0 < s)
    (h : W.height z = 0) : W.avg w s (fun _ => z) = z := by
  simpa using W.dist_avg_const (w := w) (z := z) hs le_rfl (by simp [h])

theorem IsAdmissibleFlagOperation.move (e : ∀ i, Ω i ≃ Ω' i) : IsAdmissibleFlagOperation fun i => W.move (e i) where
  dist_le i y z := (W.dist_move (e i) y z).le
  height i y h := (W.height_move (e i) y).trans h
  avg i _ _ _ _ m := W.avg_move (e i) m
  tame t := t.move (S := fun _ => W.toSystem) e

theorem IsAdmissibleFlagOperation.oplus [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {b : ∀ i, W.Flag (Ω' i)} (hb : ∀ i, W.height (b i) = 0)
    (tb : I.Tame b) : IsAdmissibleFlagOperation fun i (y : W.Flag (Ω i)) => W.oplus (b i) y where
  dist_le i y z := (W.dist_oplus_le ..).trans (by simp)
  height i y h := by simpa [hb, h] using W.height_oplus (b i) y
  avg i _ _ _ hs m := by rw [W.avg_oplus (.const _) m, avg_neutral hs (hb i)]
  tame t := tb.oplus (S := fun _ => W.toSystem) t

end Flags

variable {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]

section Turn
variable (V : GalRep R O) (n : ℕ) {σ τ : GalQ}

open Classical in
def spin (σ : GalQ) : Res R O n ≃+ Res R O n := if h : σ ∈ V.G then Res.congr n (V.conjEquiv h).toLinearEquiv else .refl _

variable {V n}

theorem spin_apply (h : σ ∈ V.G) (x : Res R O n) : spin V n σ x = Res.map n (V.conj σ) x := by
  obtain ⟨x, rfl⟩ := Res.mk_surjective x
  rw [spin, dite_eq_left h]
  exact congrArg (Res.mk R n) (V.conjEquiv_apply h x)

variable [Module.Finite R O]

theorem move_spin (hσ : σ ∈ V.G) (hτ : τ ∈ V.G) (y : W.Flag (Res R O n)) :
    W.move (spin V n σ).toEquiv (W.move (spin V n τ).toEquiv y) = W.move (spin V n (σ * τ)).toEquiv y := by
  rw [W.move_move]
  congr 1
  ext x
  simp [spin_apply, hσ, hτ, mul_mem hσ hτ, Res.map_map, V.conj_mul hσ hτ]

theorem move_spin_ker (h : σ ∈ V.ker n) (y : W.Flag (Res R O n)) : W.move (spin V n σ).toEquiv y = y := by
  convert W.move_refl y
  ext x
  obtain ⟨x, rfl⟩ := Res.mk_surjective x
  refine (spin_apply h.1 _).trans (Res.mk_eq_mk.2 ?_)
  rw [GalRep.conj_apply, show V.ρ σ * x * V.ρ σ⁻¹ - x = (V.ρ σ - 1) * (x * V.ρ σ⁻¹) + x * (V.ρ σ⁻¹ - 1) by noncomm_ring]
  exact add_mem (mem_mults_mul h.2 _) (mul_mem_mults x (inv_mem h).2)

end Turn

variable [Module.Finite R O] {V : I → GalRep R O} {tr : O →ₗ[R] R} {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
  {v : I → AlgebraicPrime} {n t : I → ℕ} {T : ∀ i, W.Flag (Res R O (n i)) → W.Flag (X i)} {Λ : ∀ i, W.Flag (X i)}

variable (W V tr) in
structure Given : Prop where
  small : Small V tr
  neutral (n t : ℕ) : t ≤ n → W.height (W.β R n t) = 0
  lowβ (s : I → ℝ) : W.LowLattice (fun _ => W.β R) s
  low {s : I → ℝ} : (∀ i, 0 < s i) → W.LowLattice (Z W V s) s

variable (V v t T Λ) in
structure Test : Prop where
  good : Good V fun i => (v i).p
  frob : ∀ᶠ i in I.𝒰, (v i).frob ∈ (V i).G
  modulus : I.Modulus n
  le : t ≤ n
  wrap : IsAdmissibleFlagOperation T
  height (i) : W.height (Λ i) = 0
  tame : I.Tame Λ
  inv : ∀ᶠ i in I.𝒰, ∃ e : X i ≃ X i, W.move e (Λ i) = Λ i ∧
    ∀ y, T i (W.move (spin (V i) (n i) (v i).frob).toEquiv y) = W.move e (T i y)

variable (V t T) in
abbrev seen (i : I) (σ : GalQ) (s : ℝ) : W.Flag (X i) :=
  T i (W.move (spin (V i) (n i) σ⁻¹).toEquiv ((V i).shtuka W s (n i) (t i)))

variable (V t T Λ) in
def value (σ : I → GalQ) (ω : I → W.Place) (Δ s : I → ℝ) : ℝ :=
  (W.fibre I ω Δ).pairing (fun i => seen V t T i (σ i) (s i)) Λ

variable [HeightAverageLaws]

omit [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] in
theorem Test.normed (h : Test V v t T Λ) (g : Given W V tr) (σ : I → GalQ) {s : I → ℝ} (hs : ∀ i, 0 < s i) :
    I.Normed fun i => seen V t T i (σ i) (s i) :=
  (h.wrap.tame ((IsAdmissibleFlagOperation.move _).tame ((g.low hs).box n t h.modulus h.le).tame)).normed

variable [W.HasScaling] [HasHorizon W]

theorem Test.model (h : Test V v t T Λ) (g : Given W V tr) : ∃ (m : I → ℝ) (G : I → W.Place → ℝ → ℝ → ℝ),
    I.HasSize m 0 ∧ (∀ᶠ i in I.𝒰, Periodic W (v i).p (m i) 4 (G i)) ∧ ∀ ε > 0, ∀ᶠ i in I.𝒰, ∀ ω σ, σ ∈ (V i).G →
      W.pri ω = σ • v i → ∀ Δ u, |G i ω Δ u - pairAt ω Δ (seen V t T i σ (exp u)) (Λ i)| ≤ ε * I.U i := by
  obtain ⟨κ, L⟩ := HeightedPlaceSystem.HasScaling.laws (W := W)
  obtain ⟨H⟩ := HasHorizon.horizon (W := W) g.small h.good h.modulus
  have wr := h.wrap.comp (IsAdmissibleFlagOperation.move (W := W) fun i => resEquiv (n i) (TensorProduct.rid R O))
  let C i := hmarks W (V i) (H.g i) (W.β R (n i) (t i))
  let D i u := T i (W.move (resEquiv (n i) (TensorProduct.rid R O)) (C i u))
  have sC (i) : (H.K i).Sees (C i) := fun k hk u => by simp only [C, hmarks, H.sees i k hk u]
  have sD (i) : (H.K i).Sees (D i) := fun k hk u => by simp only [D, sC i k hk u]
  have tD (u : I → AlgebraicPrime) : I.Tame fun i => D i (u i) :=
    wr.tame ((((g.lowβ 1).box n t h.modulus h.le).tame.along _).dil (.of_forall fun _ => le_rfl))
  have cap {i} {D : AlgebraicPrime → W.Flag (X i)} (s : (H.K i).Sees D) (e : ∀ u, W.height (D u) = 0) :
      Capped (H.K i) (I.U i) fun u => clip (D u) (-I.U i) (I.U i) :=
    ⟨fun k hk u => by simp only [s k hk u], fun u => le_bot_iff.1 ((W.height_clip_le₂ ..).trans (e u).le),
      fun u => clip_mem_Icc_const _ (by linarith [I.U_pos i])⟩
  have hD (i u) : W.height (D i u) = 0 := wr.height i _ <| by
    have := le_bot_iff.1 ((W.height_along (Res.map (n i) (TensorProduct.mk R O R ((V i).ρ (H.g i u)))) _).trans
      (g.neutral _ _ (h.le i)).le)
    simp only [C, hmarks, GalRep.mark, W.height_dil, this]
    simp
  let M i := max (H.C i) (I.U i ^ 2)
  obtain ⟨G, hG⟩ := I.skolem <| H.marks.mono fun i m => exists_periodic L (v i) (M := M i)
    (m (le_max_left _ _) (fun _ _ _ => rfl) (fun _ => ⟨anchor_nonpos (by norm_num),
      GaussianFoundations.Flag.const_zero.ge⟩) fun _ => by simp [W.height_zero]) (I.one_le i) (cap (sD i) (hD i))
    (cap (D := fun _ => Λ i) (fun _ _ _ => rfl) fun _ => h.height i)
  refine ⟨fun i => M i ^ κ, G, (H.size.max (I.hasSize_U.pow₀ 2)).pow₀ κ, hG.mono fun i k => ?_, fun ε hε => ?_⟩
  · refine ⟨k.1.continuous, k.1.period, fun o le => (k.1.depth o le).trans ?_⟩
    have : I.U i ^ 2 ≤ M i := le_max_right _ _
    gcongr
    rw [div_le_iff₀ (by nlinarith [I.U_pos i])]
    linarith
  have close : ∀ᶠ i in I.𝒰, ∀ x : GalQ × ℝ, x.1 ∈ (V i).G → ∀ ω Δ,
      |pairAt ω Δ (horizontal W (H.w i) (fun u => clip (D i u) (-I.U i) (I.U i)) (exp x.2) x.1)
        (clip (Λ i) (-I.U i) (I.U i)) - pairAt ω Δ (seen V t T i x.1 (exp x.2)) (Λ i)| ≤ ε * I.U i := by
    refine I.uniform_on fun x hx => Near.pairAt (fun δ hδ => ?_) (near_clip_of_tame h.tame)
      (h.normed g _ fun _ => exp_pos _) h.tame.normed hε
    filter_upwards [hx, I.uniform (P := fun i u => dist (clip (D i u) (-I.U i) (I.U i)) (D i u) ≤ δ / 2 * √(I.U i))
      fun u => near_clip_of_tame (tD u) _ (half_pos hδ),
      near_of_same (H.same (s := fun i => exp (x i).2) (fun _ => exp_pos _) (g.lowβ _) h.le hx) _ (half_pos hδ)]
      with i hx a b
    have mD : ((H.w i).translate (x i).1).Marks _ := (sees_loc (sees_smul (sD i) (x i).1⁻¹)).marks
    refine (dist_triangle _ (horizontal W (H.w i) (D i) (exp (x i).2) (x i).1) _).trans
      ((add_le_add (W.dist_avg_le (exp_pos _) (mD.comp (clip · (-I.U i) (I.U i))) mD fun u _ => a _)
        (le_trans ?_ b)).trans_eq (by ring))
    rw [horizontal_eq, wr.avg i (exp_pos _) (sees_loc (sees_smul (sC i) (x i).1⁻¹)).marks, ← horizontal_eq]
    refine (h.wrap.dist_le i _ _).trans_eq ?_
    rw [← W.dist_move (spin (V i) (n i) (x i).1).toEquiv, move_spin hx (inv_mem hx), mul_inv_cancel,
      move_spin_ker (one_mem _), ← W.dist_move (resEquiv (n i) (TensorProduct.rid R O)), W.move_move, W.move_move]
    congr 2
    ext z
    change spin _ _ _ (Res.map _ _ z) = Res.map _ _ (twist R _ _ _ z)
    rw [spin_apply hx, twist_apply _ _ _ hx, Res.map_map, Res.map_map]
    congr 2
    ext
    simp
  filter_upwards [hG, close, h.inv, h.frob, H.marks] with i hG close ⟨e, e₁, e₂⟩ hF m ω σ hσ hω Δ u
  have good := (m (Ω := Unit) (D := fun _ => 0) (H := 0) le_rfl (fun _ _ _ => rfl) (fun _ =>
    ⟨anchor_nonpos (by norm_num), GaussianFoundations.Flag.const_zero.ge⟩) fun _ => by simp [W.height_zero]).good
  refine hG.2 ω Δ u _ _ (char_eq hω) fun τ hτ => ?_
  obtain ⟨k, hk⟩ := Galois.Unram.decomposition (H := (H.K i).H.toSubgroup) (S := (H.K i).S) (v := v i) (δ := σ⁻¹ * τ)
    (fun v a σ b => (H.K i).unram v σ a b) (H.K i).H.isOpen good.1 good.2.2 (by rw [mul_smul, ← hτ, hω, inv_smul_smul])
  have hk : ((v i).frob ^ k)⁻¹ * (σ⁻¹ * τ) ∈ (V i).ker (n i) := H.ker i _ hk
  have hτ : τ ∈ (V i).G := by simpa using mul_mem hσ (mul_mem (pow_mem hF k) hk.1)
  have inv (k : ℕ) (y) : pairAt ω Δ (T i (W.move (spin (V i) (n i) ((v i).frob ^ k)).toEquiv y)) (Λ i) =
      pairAt ω Δ (T i y) (Λ i) := by
    induction k with
    | zero => rw [pow_zero, move_spin_ker (one_mem _)]
    | succ k ih => rw [pow_succ', ← move_spin hF (pow_mem hF k), e₂, ← ih, ← pairAt_move ω Δ e (T i _), e₁]
  have := close (τ, u) hτ ω Δ
  dsimp only [seen] at this
  rw [← move_spin_ker hk (W.move _ _), ← inv k, move_spin hk.1 (inv_mem hτ),
    move_spin (pow_mem hF k) (mul_mem hk.1 (inv_mem hτ)),
    show (v i).frob ^ k * (((v i).frob ^ k)⁻¹ * (σ⁻¹ * τ) * τ⁻¹) = σ⁻¹ by group] at this
  rw [horizontal_eq (C := fun _ => clip (Λ i) _ _),
    avg_neutral (exp_pos u) (le_bot_iff.1 ((W.height_clip_le₂ ..).trans (h.height i).le))]
  exact this

theorem Test.depth (h : Test V v t T Λ) (g : Given W V tr) : ∃ m, I.HasSize m 0 ∧ ∀ σ ω s, Anchored W V v σ ω →
    (∀ i, 0 < s i) → value V t T Λ σ ω 0 s ≤ value V t T Λ σ ω (s / m) s := by
  obtain ⟨m, G, hm, per, close⟩ := h.model g
  refine ⟨m, hm, fun σ ω s a hs => le_of_forall_pos_le_add fun ε hε => ?_⟩
  have ε5 : 0 < ε / 5 := by positivity
  obtain ⟨c, hc, c1⟩ := (((W.fibre I ω (s / m)).pairing_spec (h.normed g σ hs) h.tame.normed ε5).and
    (Ioo_mem_nhdsGT one_pos)).exists
  refine (eventually_const (f := (I.𝒰 : Filter I))).1 ?_
  filter_upwards [hc, Metric.tendsto_nhds.1 (tendsto_pairAt ω (h.normed g σ hs) h.tame.normed) _ ε5, per, close _ ε5,
    a.mem, a.pri, hm.pos, I.tendsto.eventually_ge_atTop (20 / ε)] with i h1 h2 per close hσ hω m0 big
  change |pairAt (ω i) (c * (s i / m i)) _ _ / I.U i - value V t T Λ σ ω (s / m) s| < _ at h1
  change |_ - value V t T Λ σ ω 0 s| < _ at h2
  have U := I.U_pos i
  have d := per.depth (ω := ω i) (Δ := c * (s i / m i)) (u := log (s i))
    (char_eq hω)
    (by rw [exp_log (hs i)]; exact mul_le_of_le_one_left (div_pos (hs i) m0).le c1.2.le)
  have k1 := close _ _ hσ hω (c * (s i / m i)) (log (s i))
  have k2 := close _ _ hσ hω 0 (log (s i))
  rw [exp_log (hs i), abs_le] at k1 k2
  have h1 := (div_lt_iff₀ U).1 (sub_lt_iff_lt_add.1 (abs_lt.1 h1).2)
  have h2 := (lt_div_iff₀ U).1 (lt_sub_iff_add_lt.1 (abs_lt.1 h2).1)
  rw [div_le_iff₀ hε] at big
  exact le_of_mul_le_mul_right (by linarith [k1.2, k2.1]) U

theorem Test.transfer (h : Test V v t T Λ) (g : Given W V tr) {k d : ℝ} (hk : |k| = 1) {σ' ω'} (a' : Anchored W V v σ' ω')
    (up : ∀ s : ℕ → I → ℝ, (∀ j i, 0 < s j i) → ∃ σ ω, Anchored W V v σ ω ∧ ∀ j, k * value V t T Λ σ ω 0 (s j) ≤ d)
    (lo : ∀ s : I → ℝ, (∀ i, 0 < s i) → d ≤ k * value V t T Λ σ' ω' 0 s) {s : I → ℝ} (hs : ∀ i, 0 < s i) :
    k * value V t T Λ σ' ω' 0 s ≤ d := by
  obtain ⟨m, G, -, per, close⟩ := h.model g
  obtain ⟨a, a0, ha⟩ := h.good.moderate.exists_log_le
  have near {σ ω} (an : Anchored W V v σ ω) {s : I → ℝ} (hs : ∀ i, 0 < s i) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ i in I.𝒰, ∀ u, dist ((V i).shtuka W (exp u) (n i) (t i)) ((V i).shtuka W (s i) (n i) (t i)) * ‖Λ i‖ ≤
        ε * I.U i → |k * G i (ω i) 0 u - k * value V t T Λ σ ω 0 s * I.U i| ≤ 3 * ε * I.U i := by
    filter_upwards [Metric.tendsto_nhds.1 (tendsto_pairAt ω (h.normed g σ hs) h.tame.normed) _ hε, close _ hε, an.mem,
      an.pri] with i h1 close hσ hω u hu
    change |_ - value V t T Λ σ ω 0 s| < _ at h1
    have U := I.U_pos i
    have k1 := abs_le.1 (close _ _ hσ hω 0 u)
    have k2 := abs_pairAt_sub (ω i) 0 (seen V t T i (σ i) (exp u)) (Λ i) (seen V t T i (σ i) (s i)) (Λ i)
    rw [dist_self, mul_zero, add_zero] at k2
    have k2 := abs_le.1 <| k2.trans <| (mul_le_mul_of_nonneg_right
      ((h.wrap.dist_le i _ _).trans (W.dist_move _ _ _).le) (GaussianFoundations.Flag.norm_nonneg _)).trans hu
    have h2 := (lt_div_iff₀ U).1 (lt_sub_iff_add_lt.1 (abs_lt.1 h1).1)
    have h1 := (div_lt_iff₀ U).1 (sub_lt_iff_lt_add.1 (abs_lt.1 h1).2)
    rw [mul_assoc, ← mul_sub, abs_mul, hk, one_mul, abs_le]
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  have cont {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ i in I.𝒰, ∀ u u', |u - u'| ≤ δ * I.U i →
      dist ((V i).shtuka W (exp u) (n i) (t i)) ((V i).shtuka W (exp u') (n i) (t i)) * ‖Λ i‖ ≤ ε * I.U i := by
    obtain ⟨b, hb⟩ := h.tame.normed
    obtain ⟨δ, δ0, hδ⟩ := HasHorizon.z_continuous (W := W) g.small h.modulus h.le (ε / (|b| + 1)) (by positivity)
    refine ⟨δ, δ0, ?_⟩
    filter_upwards [hb, hδ] with i hb hδ u u' le
    have hb : ‖Λ i‖ ≤ (|b| + 1) * √(I.U i) := hb.trans (by gcongr; linarith [le_abs_self b])
    refine (mul_le_mul (hδ u u' le) hb (GaussianFoundations.Flag.norm_nonneg _) (by positivity)).trans_eq ?_
    conv_rhs => rw [← Real.sq_sqrt (I.U_nonneg i)]
    field_simp
  by_contra! lt
  obtain ⟨η, η0, hη⟩ := exists_pos_add_of_lt' lt
  obtain ⟨δ₁, p₁, c₁⟩ := cont (show 0 < η / 6 by positivity)
  obtain ⟨θ, θ0, θ1, θa⟩ : ∃ θ > 0, θ ≤ 1 ∧ θ * a ≤ δ₁ :=
    ⟨min 1 (δ₁ / a), by positivity, min_le_left _ _, (le_div_iff₀ a0).1 (min_le_right _ _)⟩
  have hε : 0 < θ * η / 24 := by positivity
  obtain ⟨δ, p₂, c₂⟩ := cont hε
  obtain ⟨σ, ω, an, up⟩ := up (fun j i => exp (j * (δ * I.U i))) fun _ _ => exp_pos _
  have low : ∀ᶠ i in I.𝒰, ∀ u, (d - θ * η / 8) * I.U i ≤ k * G i (ω' i) 0 u := I.uniform fun u => by
    filter_upwards [near a' (s := fun i => exp (u i)) (fun _ => exp_pos _) hε] with i e
    have U := I.U_pos i
    have := (abs_le.1 (e (u i) (by rw [dist_self, zero_mul]; positivity))).1
    nlinarith [lo (fun i => exp (u i)) fun _ => exp_pos _]
  refine (eventually_const (f := (I.𝒰 : Filter I))).1 ?_
  filter_upwards [per, ha, c₁, c₂, low, near a' hs (show 0 < η / 6 by positivity), h.good.prime, an.pri, a'.pri,
    (eventually_all_finset (.Iic ⌊a / δ⌋₊)).2 fun j _ => near an (s := fun i => exp ((j : ℕ) * (δ * I.U i)))
      (fun _ => exp_pos _) hε] with i per ha c₁ c₂ low n₁ hp hω hω' n₂
  have U := I.U_pos i
  have := per.le (k := k) (a := (d + θ * η / 8) * I.U i) (c := (d + η / 2) * I.U i) (t := log (s i)) hp
    (char_eq hω)
    (char_eq hω') θ0.le θ1 (fun u hu => ?_) low fun u hu => ?_
  · nlinarith [mul_pos (mul_pos θ0 η0) U, mul_pos θ0 (mul_pos (mul_pos θ0 η0) U)]
  · have pos := mul_pos p₂ U
    have f₁ := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg hu.1 pos.le))
    have f₂ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (u / (δ * I.U i)))
    have := (abs_le.1 (n₂ ⌊u / (δ * I.U i)⌋₊ (Finset.mem_Iic.2 (Nat.floor_mono (by
      rw [div_le_div_iff₀ pos p₂]; nlinarith [hu.2]))) u (c₂ _ _ (abs_le.2 ⟨by linarith, by linarith⟩)))).2
    nlinarith [up ⌊u / (δ * I.U i)⌋₊]
  · have e := c₁ u (log (s i)) (abs_le.2 ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩)
    rw [exp_log (hs i)] at e
    have := (abs_le.1 (n₁ u e)).1
    rw [← hη] at this
    linarith

end ShtukaTheory.Shtuka.EveryPrime₂
