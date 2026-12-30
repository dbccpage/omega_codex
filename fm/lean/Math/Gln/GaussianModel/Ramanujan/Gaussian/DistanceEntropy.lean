import Gln.GaussianModel.Ramanujan.Gaussian.HardFlagDescendants
import Gln.GaussianModel.Ramanujan.Gaussian.Cubes
import Gln.GaussianModel.Foundations.ChargedBits.Covariances

noncomputable section

namespace RamanujanBound.Gauss
open GaussianFoundations GaussianFoundations.Flag Maass Finset Filter Topology Real

variable {L : Lin} [Tensor L] [Complete L]

theorem exists_logarithmic [h : IsHard L] {ε : ℝ} (pos : 0 < ε) : ∃ B, ∀ N, ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (s : Hidden L σ), ∃ c > 0,
    s.Stable N c⁻¹ ∧ ∀ m ∈ Icc 1 N, (1 - ε) * logb 2 m - B ≤ c * s.price m ^ 2 ∧ c * s.price m ^ 2 ≤ logb 2 m + 1 := by
  obtain ⟨K, h⟩ := h.out
  have k := h.1
  choose σ _ _ s c p stable low up using fun N : ℕ => exists_descendant h N (Nat.one_div_pos_of_nat (n := N))
  have nonneg N m : 0 ≤ c N * (s N).price m := mul_nonneg (p N).le (by simp)
  choose! ℓ t using fun m (q : 0 < m) => exists_limit fun N => ⟨nonneg N m, up N m q m m.lt_two_pow_self.le⟩
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  have large (a : ℕ) : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), a ≤ N := Nat.hyperfilter_le_atTop (eventually_ge_atTop a)
  obtain ⟨r, rp, hi, lo⟩ := exists_rate (ℓ := ℓ) (C := 8 * K) (fun m q => ge_of_tendsto' (t m q) (nonneg · m))
    (fun a qa b qb => by
      have := NeZero.of_pos qa; have := NeZero.of_pos qb
      refine (le_of_tendsto_of_tendsto (((t a qa).pow 2).add ((t b qb).pow 2)) (((t _ (mul_pos qb qa)).pow 2).add small) ?_).trans_eq (add_zero _)
      filter_upwards [large a, large b] with N la lb
      have := sub_le_comm.1 (stable N a la b (mem_Icc.2 ⟨qb, lb⟩))
      rw [le_div_iff₀ (pow_pos (p N) 2)] at this
      linarith [mul_le_mul_of_nonneg_left ((s N).price_flagDisplacement_sq_add_le_mul a b) (sq_nonneg (c N))])
    (fun a q b l => le_of_tendsto_of_tendsto' (t a q) ((t b (q.trans_le l)).add_const _) fun N => by
      have := NeZero.of_pos q
      have u := up N 2 two_pos 1 le_rfl
      rw [Nat.cast_one, sqrt_one] at u; linarith [mul_le_mul_of_nonneg_left ((s N).price_flagDisplacement_le l) (p N).le])
    (fun m q j l => le_of_tendsto' ((t m q).pow 2) fun N => (pow_le_pow_left₀ (nonneg N m) (up N m q j l) 2).trans (by
      rw [mul_pow, sq_sqrt j.cast_nonneg]; gcongr; norm_num))
    (lt_of_lt_of_le (by positivity) (ge_of_tendsto' (t 2 two_pos) low))
  obtain ⟨B, lo⟩ := lo (ε * r) (by positivity)
  refine ⟨B / r + 1, fun N => ?_⟩
  obtain ⟨n, l, e, near⟩ := ((large N).and ((small.eventually_le_const rp).and ((Icc 1 N).eventually_all.2 fun m q =>
    ((t m (mem_Icc.1 q).1).pow 2).eventually (Icc_mem_nhds (sub_lt_self _ rp) (lt_add_of_pos_right _ rp))))).exists
  have := p n
  refine ⟨_, _, _, s n, c n ^ 2 / r, by positivity, fun a _ la b lb => le_trans ?_ (stable n a (la.trans l) b (Icc_subset_Icc_right l lb)), fun m q => ?_⟩
  · rw [inv_div]; gcongr
  · rw [div_mul_eq_mul_div, le_div_iff₀ rp, div_le_iff₀ rp]
    constructor <;> linarith [(near m q).1, (near m q).2, hi m (mem_Icc.1 q).1, lo m (mem_Icc.1 q).1, div_mul_cancel₀ B rp.ne']

theorem exists_nearestSplitFlagRep [IsHard L] (Ω : Type) [Fintype Ω] [Nonempty Ω] {ε : ℝ} (pos : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (y : Var Ω → GaussianFoundations.Flag (L.Sub ι)) (m : ℝ), ∃ c > 0, (∀ P, IsBdd (y P) ∧ (y P).mean = m) ∧
      ∀ P Q, 2 * (P ⊔ Q).H - P.H - Q.H - ε ≤ c * normalisedDist (y P) (y Q) ^ 2 ∧ (P ≤ Q → c * normalisedDist (y P) (y Q) ^ 2 ≤ Q.H - P.H + ε) := by
  have top := (⊤ : Var Ω).H_nonneg
  obtain ⟨δ, d, e⟩ : ∃ δ > 0, δ * ((⊤ : Var Ω).H + ε / 8) = ε / 8 := ⟨ε / 8 / _, by positivity, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨B, h⟩ := exists_logarithmic (L := L) d
  obtain ⟨M, big, X, _, _, f, sup, u⟩ := Var.exists_uniform Ω (show 0 < ε / 8 by positivity) ((|B| + 1) / (ε / 8))
  have pM : 0 < M := lt_trans (by positivity) big
  rw [gt_iff_lt, div_lt_iff₀ (by positivity)] at big
  obtain ⟨σ, _, _, s, c, pc, stable, log⟩ := h (Nat.card X)
  have mem (P : Var X) : Nat.card P.Val ∈ Icc 1 (Nat.card X) :=
    mem_Icc.2 ⟨Finite.card_pos_iff.2 (.map P.val ‹_›), Nat.card_le_card_of_surjective _ P.val_surjective⟩
  have ent P := abs_le.1 (u P).2
  have small P : δ * (f P).H ≤ ε / 8 * M := by
    rw [← e, mul_assoc]; gcongr; linarith [(ent P).2, mul_le_mul_of_nonneg_left (Var.H_mono (le_top (a := P))) pM.le]
  have mono {P Q} (l : P ≤ Q) : f P ≤ f Q := by rw [← sup_eq_right, ← sup, sup_eq_right.2 l]
  let y P := s.flag (f P).val
  have cost P : s.cost (f P).val = s.price (Nat.card (f P).Val) := by
    obtain ⟨a, h⟩ := (u P).1
    obtain ⟨e, k⟩ := exists_trivial _ h
    have : Nonempty (Fin a) := .map (e.symm · |>.1) ‹_›
    exact s.cost_dephasingSize_eq ((Equiv.prodCongr (.refl _) (Finite.equivFin _).symm).trans e) (by simp [k])
  have far P Q : M * ((P ⊔ Q).H - P.H - ε / 2) ≤ c * phase (s.read (f (P ⊔ Q)).val) (y P) ^ 2 := by
    obtain ⟨b, a, e, card, h, k⟩ := (u P).1.exists_equiv (u (P ⊔ Q)).1 (mono le_sup_left)
    have x := e.symm (Classical.arbitrary _)
    have := x.1.neZero; have := x.2.2.neZero
    have mb : b ∈ Icc 1 (Nat.card X) := mem_Icc.2 ⟨x.2.1.pos, (Nat.le_mul_of_pos_right _ x.2.2.pos).trans (card ▸ (mem_Icc.1 (mem _)).2)⟩
    have l := mul_le_mul_of_nonneg_left ((stable _ (mem_Icc.1 (mem (f P))).2 b mb).trans (pow_le_pow_left₀ phase_nonneg (s.phase_flag e h k) 2)) pc.le
    have lo := (log b mb).1
    rw [show logb 2 b = (f (P ⊔ Q)).H - (f P).H by
      rw [(u _).1.H_eq, (u _).1.H_eq, card, Nat.cast_mul, logb_mul (mod_cast x.2.1.pos.ne') (mod_cast x.2.2.pos.ne')]; ring] at lo
    linarith [mul_inv_cancel₀ pc.ne', small (P ⊔ Q), mul_nonneg d.le (f P).H_nonneg, (ent P).2, (ent (P ⊔ Q)).1, le_abs_self B]
  refine ⟨_, inferInstance, inferInstance, y, _, c / M, by positivity, fun P => ⟨(s.bdd.map _).nearestSplitFlag _, mean_nearestSplitFlag ..⟩, fun P Q => ⟨?_, fun l => ?_⟩⟩
  · have split : (nearestSplitFlag (s.read (f Q).val) (y P)).In (Splits (s.read (f (P ⊔ Q)).val)) := fun t =>
      (Splits.prod (splits_nearestSplitFlag_of (splits_nearestSplitFlag _ _) _ t) (splits_nearestSplitFlag _ _ t)).mono fun _ _ h => funext fun i => by
        rw [sup]; exact Var.val_sup.2 ⟨congrFun (congrArg Prod.fst h) i, congrFun (congrArg Prod.snd h) i⟩
    have a := far P Q
    have b := far Q P
    rw [sup_comm] at b
    have k z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ phase_nonneg (phase_le (y := z) split) 2) pc.le
    have p := mul_le_mul_of_nonneg_left (nearestSplitFlag_pythagoras (y P) (z := y Q) (splits_nearestSplitFlag _ _)) pc.le
    rw [normalisedDist_comm (nearestSplitFlag _ _)] at p; rw [div_mul_eq_mul_div, le_div_iff₀ pM]; linarith [k (y P), k (y Q)]
  · have p : s.cost (f P).val ^ 2 + normalisedDist (y P) (y Q) ^ 2 ≤ s.cost (f Q).val ^ 2 :=
      nearestSplitFlag_pythagoras _ fun t => Splits.mono (splits_nearestSplitFlag _ _ t) fun _ _ h => funext fun i => Var.le_def.1 (mono l) _ _ (congrFun h i)
    have a := (log _ (mem (f P))).1
    have b := (log _ (mem (f Q))).2
    rw [← cost, ← (u _).1.H_eq] at a b; rw [div_mul_eq_mul_div, div_le_iff₀ pM]
    linarith [mul_le_mul_of_nonneg_left p pc.le, small P, (ent P).1, (ent Q).2, le_abs_self B, mul_pos pos pM]

variable [IsRich L]

variable (L) in
open GaussianFoundations.TestsBoundedBy (even odd) in
theorem exists_rescale (ι : Type) [Finite ι] [Nonempty ι] :
    ∃ f : Flag.Map (L.Sub ι) (L.Sub Unit), f.Scales (Nat.card ι)⁻¹ ∧ ∀ X Y, f (X ⊓ Y) = f X ⊓ f Y := by
  obtain ⟨Φ, p, -⟩ := (rich_top (Ω := L)).packings ι
  have q : IsPacking (TestsBoundedBy.move odd Φ) := p.hom _
  have o {ι : Type} [Finite ι] (e : Site ↪ Site) (X : L.Sub ι) : On (.range e) (TestsBoundedBy.move e X) := by
    obtain ⟨S, c, o⟩ := exists_on X
    obtain ⟨g, h⟩ := Site.exists_extend c e.injective.injOn
    rw [TestsBoundedBy.move_eq o h]; exact On.mono (On.image o g) (Set.image_subset_iff.2 fun s m => ⟨s, (h s m).symm⟩)
  let f (X : L.Sub ι) := pack (TestsBoundedBy.move odd Φ) (TestsBoundedBy.move even X)
  have r X : rk (f X) = (Nat.card ι : ℝ)⁻¹ * rk X := by
    rw [q.rk_pack (On.indep (o even X) (o odd Φ) (by simp [Set.disjoint_left]))]; simp [inv_mul_eq_div]
  refine ⟨.ofScale f (fun _ _ l => pack_mono ((TestsBoundedBy.move even).mono l)) ?_ _ r, ⟨by simp, r⟩, fun X Y => ?_⟩
  · simp only [f, Lax.map_top, q.packs.pack_top]
  · change f _ = f _ ⊓ f _; simp only [f, Hom.map_inf, q.packs.pack_inf]

variable (L) in
theorem exists_entropic [IsHard L] (Ω : Type) [Fintype Ω] [Nonempty Ω] {ε : ℝ} (pos : 0 < ε) :
    ∃ y : Var Ω → GaussianFoundations.Flag (L.Sub Unit), IsEntropyBounded ε y ∧ ∀ P, IsBdd (y P) := by
  obtain ⟨ι, _, _, y, m, c, p, one, two⟩ := exists_nearestSplitFlagRep (L := L) Ω pos
  obtain ⟨f, s, inf⟩ := exists_rescale L ι
  let z P := √c • ((y P).map f).shift (-((Nat.card ι : ℝ)⁻¹ * m))
  have d P Q : d2 (z P) (z Q) ^ 2 = c * normalisedDist (y P) (y Q) ^ 2 := by
    rw [d2_smul _ _ (sqrt_nonneg _), d2_shift, mul_pow, s.d2_sq_eq fun _ _ => inf .., normalisedDist_sq, sq_sqrt p.le, inv_mul_eq_div]
  refine ⟨z, ⟨fun P => by simp [z, mean_smul, s.mean, (one P).2], fun P Q => d P Q ▸ (two P Q).1, fun {P Q} => d P Q ▸ (two P Q).2⟩, fun P => ?_⟩
  have k {w : GaussianFoundations.Flag (L.Sub Unit)} {φ} (h : Score φ) (b : IsBdd w) : IsBdd (w.comp φ h) :=
    let ⟨_, _, a, b⟩ := isBdd_iff.1 b; isBdd_iff.2 ⟨_, _, (const_comp h).ge.trans (comp_mono h a), (comp_mono h b).trans_eq (const_comp h)⟩
  exact k _ (k _ ((one P).1.map f))

theorem hasEntropic [IsHard L] : HasEntropyBoundedFlags L := fun Ω _ _ _ pos => (exists_entropic L Ω pos).imp fun _ => And.left

end RamanujanBound.Gauss
