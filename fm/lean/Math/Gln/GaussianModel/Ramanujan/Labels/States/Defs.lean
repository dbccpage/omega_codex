import Gln.GaussianModel.Ramanujan.Labels.States.RescaledCopies
import Gln.GaussianModel.Ramanujan.Labels.Symbols.OneStage

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations Maass Lin.Sub MeasureTheory
open GaussianFoundations.Laurent (Op)

variable {L : Lin} [Tensor L] {Γ Ω : Type} [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω] {μ : Measure Ω}

structure States (μ : Measure Ω) (T : Finset Γ) (D : Finset (Set Ω)) (ε : ℝ) {I J ι : Type} [Fintype I] [Fintype J] [Finite ι] (m : ℝ)
    (π : I → L.Map ι ι) (n : I → ℕ) (β : SimpleFunc Ω (I × J → L.Sub ι)) (Small : (I → L.Map ι ι) → Prop) (ρ : Γ → I → L.Map ι ι) : Prop where
  idem : π * π = π
  pos : 0 < ∑ i, n i * rk (π i).range
  small {y} : Small y → Commute π y ∧ ∑ i, n i * rk (y i).range ≤ ε * ∑ i, n i * rk (π i).range
  le (ω) : ∑ q, rk (β ω q) ≤ m
  spread (x : I → L.Map ι ι) : (∑ i, n i * rk (x i * π i).range) / ∑ i, n i * rk (π i).range ≤ (∫ ω, ∑ q, rk ((x q.1).image (β ω q)) ∂μ) / m + ε
  colour : ∀ C ∈ D, ∃ x y, Commute π x ∧ Small y ∧ ∀ ω q, ∀ v ∈ β ω q, (1 - y q.1) (x q.1 v) = (1 - y q.1) (C.indicator (fun _ => v) ω)
  commute (γ) : Commute π (ρ γ)
  one : ρ 1 = 1
  mul : ∀ γ ∈ T, ∀ δ ∈ T, γ * δ ∈ T → ∃ y, Small y ∧ ∫ ω, ∑ q, rk ((((1 - y) * (ρ (γ * δ) - ρ γ * ρ δ)) q.1).image (β ω q)) ∂μ ≤ ε * m
  move : ∀ γ ∈ T, ∃ y, Small y ∧ ∫ ω, ∑ q, exc ((((1 - y) * ρ γ) q.1).image (β ω q)) (((1 - y) q.1).image (β (γ • ω) q)) ∂μ ≤ ε * m

variable [Complete L] [IsRich L] [MeasurableConstSMul Γ Ω] [IsProbabilityMeasure μ] {T : Finset Γ} {D : Finset (Set Ω)} {ε m : ℝ} {I J ι : Type} [Fintype I] [Fintype J] [Finite ι]
  {π : I → L.Map ι ι} {n : I → ℕ} {β : SimpleFunc Ω (I × J → L.Sub ι)} {Small : (I → L.Map ι ι) → Prop} {ρ : Γ → I → L.Map ι ι}

theorem exists_commute_inverse {R : Type} [Ring R] {e x y : R} (i : e * e = e) (c : Commute e x) (h : x * y * x = x) : ∃ z, Commute e z ∧ x * z * x = x := by
  have i' (a) : e * (e * a) = e * a := by rw [← mul_assoc, i]
  have key {f : R} (c : Commute f x) : x * (f * y * f) * x = f * f * x := by
    rw [show x * (f * y * f) * x = x * f * y * (f * x) by noncomm_ring, ← c.eq]; nth_rw 2 [c.eq]
    rw [show f * x * y * (x * f) = f * (x * y * x) * f by noncomm_ring, h, mul_assoc, ← c.eq, mul_assoc]
  refine ⟨e * y * e + (1 - e) * y * (1 - e), ?_, ?_⟩
  · simp [Commute, SemiconjBy, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, i, i']
  · rw [mul_add, add_mul, key c, key ((Commute.one_left x).sub_left c)]; simp [mul_sub, sub_mul, i]

theorem States.stage (S : States μ T D ε m π n β Small ρ) (pos : 0 < m) (le : m ≤ Nat.card ((I × J) × ι)) : Nonempty (Stage L μ T D ε) := by
  classical
  let R := Subring.centralizer {π}
  have mem {x} : x ∈ R ↔ Commute π x := by simp [R, Subring.mem_centralizer_iff]; rfl
  obtain ⟨op, norm⟩ : ∃ op : R →+* Op L, ∀ x, ‖op x‖ = (∑ i, n i * rk (x.1 i * π i).range) / ∑ i, n i * rk (π i).range := by
    let B := block (L := L) (ι := ι) (Sigma.fst : (Σ i, Fin (n i)) → I)
    have r (x) : rk (B x).range = ∑ i, n i * rk (x i).range := by simp [B, rk_block, Fintype.sum_sigma]
    obtain ⟨G, _, θ, o, -, -, -, mul, one, norm⟩ := exists_compress (e := B π) (by rw [← map_mul, S.idem]) (r π ▸ S.pos)
    refine ⟨.mk' ⟨⟨fun x => θ o (B x), by simpa⟩, fun x y => ?_⟩ (by simp), fun x => (norm _).trans ?_⟩
    · have := mul o (B (x * y)) 1
      rw [one, mul_one, mul_one, ← map_mul, mul_assoc, ← (mem.1 y.2).eq, map_mul B, map_mul B, mul] at this; exact this.symm
    · rw [← map_mul, ← map_mul, (mem.1 x.2).eq, mul_assoc, S.idem, r, r]; rfl
  have norm_le {x : R} {δ} (h : ∑ i, n i * rk (x.1 i).range ≤ δ * ∑ i, n i * rk (π i).range) : ‖op x‖ ≤ δ := by
    rw [norm, div_le_iff₀ S.pos]
    exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((endRank L ι).mul_le_left ..) (by simp)).trans h
  obtain ⟨s, idem, size⟩ := exists_idempotent (L := L) pos.le le
  obtain ⟨G, _, θ, o, bound, left, right, mul, one, exact⟩ := exists_compress idem (size ▸ pos)
  rw [size] at bound exact
  choose! f hf using fun Y (l : rk Y ≤ m) => exists_onto (X := s.range) (Y := Y) (size ▸ l)
  have hb (ω) := hf (pi (β ω)) (by simpa using S.le ω)
  let B := block (L := L) (ι := ι) (Prod.fst : I × J → I)
  have img (x ω) : (B x * f (pi (β ω))).range = pi fun q => (x q.1).image (β ω q) := by
    rw [Lin.Map.range, image_mul]; exact (congrArg _ (hb ω).1).trans (image_block ..)
  have img' (x ω) : (B x * f (pi (β ω))).image s.range = pi fun q => (x q.1).image (β ω q) := by rw [image_mul, (hb ω).2, image_block]
  choose! y small move using S.move
  choose c hc using exists_factor (L := L) (ι := (I × J) × ι)
  refine ⟨{
    R, A := L.Map ((I × J) × ι) ((I × J) × ι), G, op, π := θ, norm_π := bound, left, right, Φ := B.comp R.subtype, b := β.map fun X => f (pi X)
    ν := ⟨fun a => rk a.range / m, by simp, fun a b => by rw [← add_div]; exact div_le_div_of_nonneg_right ((endRank ..).add_le a b) pos.le,
      fun a b => div_le_div_of_nonneg_right ((endRank ..).mul_le_left a b) pos.le, fun a b => div_le_div_of_nonneg_right ((endRank ..).mul_le_right a b) pos.le⟩
    char p _ := Subtype.ext (funext fun _ => cast_char L ι)
    ρ γ := ⟨ρ γ, mem.2 (S.commute γ)⟩, ρ_one := Subtype.ext S.one, Θ := θ o
    c γ := (β.pair (β.comp (γ • ·) (measurable_const_smul γ))).map fun X => s * c (B ((1 - y γ) * ρ γ) * f (pi X.1)) (B (1 - y γ) * f (pi X.2) * s)
    π_c g a γ ω := (mul ..).trans (congrArg _ (by simpa [one] using (mul o 1 _).symm))
    rank_b ω := (div_le_one pos).2 (by simpa [(hb ω).1] using S.le ω)
    regular x := ?_, spectators t δ l := ?_, spread x := ?_, colour C h := ?_, ρ_mul γ a δ b c := ?_, move γ h := ?_ }⟩
  · choose r _ h using fun i => exists_section (x.1 i) ⊤
    obtain ⟨z, c, e⟩ := exists_commute_inverse S.idem (mem.1 x.2) (y := r) (funext fun i => Lin.Map.ext fun v => h i v trivial)
    exact ⟨⟨z, mem.2 c⟩, Subtype.ext e⟩
  · obtain ⟨η, p, l⟩ := exists_pos_mul_lt (mul_pos l S.pos) (∑ i, (n i : ℝ))
    obtain ⟨k, φ, c, r⟩ := spectators_end L ι (Finset.univ.biUnion fun i => insert (π i) (t.image (·.1 i))) η p
    refine ⟨k, ((Pi.constRingHom I _).comp φ).codRestrict R fun M => mem.2 (funext fun i => ((c M).2 (π i) (by grind)).symm),
      fun M => ⟨trivial, fun x m => Subtype.ext (funext fun i => (c M).2 (x.1 i)
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ m)⟩))⟩, (opRank_apply ..).trans_le (norm_le (le_trans ?_ l.le))⟩
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left r (by simp)
  · choose r mr hr using fun a : L.Map ((I × J) × ι) ((I × J) × ι) => exists_section a s.range
    choose g hg using fun a => right (r (B x * a)) o
    have key (a) : ‖θ o (r a * a - 1)‖ ≤ 1 - rk (a.image s.range) / m := by
      have : a.image s.range ≤ a.image (s.range ⊓ (r a * a - 1).ker) := Lin.Map.image_le_iff.2 fun v m =>
        Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, mem_inf.2 ⟨mr a _, by simp [hr a v m]⟩, hr a v m⟩)
      have h := (endRank ..).mul_le_right s ((r a * a - 1) * s)
      rw [endRank_apply _ _ (_ * s), Lin.Map.range, image_mul, endRank_apply, ← mul_assoc] at h
      rw [exact, one_sub_div pos.ne']; gcongr
      linarith [(rk_mono this).trans (a.rk_image_le _), (r a * a - 1).rk_exact s.range]
    refine ⟨g, (integral_mono (integrable_step μ (β.map fun X => f (pi X)) fun a => ‖θ (g a) (B x * a) - 1‖)
      (integrable_step μ β fun X => 1 - (∑ q, rk ((x.1 q.1).image (X q))) / m) fun ω => ?_).trans ?_⟩
    · simpa only [hg, map_sub, one, img', rk_pi, SimpleFunc.map_apply] using key (B x * f (pi (β ω)))
    rw [integral_sub (integrable_const _) (integrable_step μ β fun X => (∑ q, rk ((x.1 q.1).image (X q))) / m), integral_div, norm]
    simp only [integral_const, probReal_univ, one_smul]; linarith [S.spread x]
  · obtain ⟨x, y, c, l, e⟩ := S.colour C h
    refine ⟨⟨x, mem.2 c⟩, ⟨y, mem.2 (S.small l).1⟩, norm_le (S.small l).2, fun ω => Lin.Map.ext fun v => funext fun k => ?_⟩
    have := congrFun (e ω k.1 _ (mem_pi.1 ((hb ω).1.le (x := f (pi (β ω)) v) (by simp)) k.1)) k.2
    by_cases i : ω ∈ C <;> simpa [i, B, block_apply, -map_sub] using this
  · obtain ⟨y, l, e⟩ := S.mul γ a δ b c
    refine ⟨⟨y, mem.2 (S.small l).1⟩, norm_le (S.small l).2, (integral_div ..).trans_le ((div_le_iff₀ pos).2 (le_trans (le_of_eq ?_) e))⟩
    congr with ω; rw [← rk_pi, ← img]; simp [mul_assoc, sub_mul]
  · refine ⟨⟨y γ, mem.2 (S.small (small γ h)).1⟩, norm_le (S.small (small γ h)).2, (integral_div ..).trans_le ((div_le_iff₀ pos).2 (le_trans ?_ (move γ h)))⟩
    refine integral_mono_of_nonneg (.of_forall fun _ => rk_nonneg _) (integrable_step μ (β.pair (β.comp (γ • ·) (measurable_const_smul γ)))
      fun X => ∑ q, exc ((((1 - y γ) * ρ γ) q.1).image (X.1 q)) (((1 - y γ) q.1).image (X.2 q))) (.of_forall fun ω => ?_)
    have := hc (B ((1 - y γ) * ρ γ) * f (pi (β ω))) (B (1 - y γ) * f (pi (β (γ • ω))) * s)
    rw [img, Lin.Map.range.eq_1 (_ * s), image_mul _ s, img', exc_pi_pi_eq_sum] at this
    refine le_trans (le_of_eq (congrArg (endRank L _) ?_)) this
    rw [mul_sub]; simp only [map_mul B]; rfl

end RamanujanBound.Labels
