import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Defs
import Gln.GaussianModel.FormsAsCovers.Cover.Model.HeightBoundCost
import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Negligible

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology FormsAsCovers.Powers FormsAsCovers.Cover.Model
open Grand.Volume (Exact Rep)
open FormsAsCovers.Blur.True (ground)
open scoped Pointwise Grand.Volume

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {X Y M : Sys Ω} {μ θ C δ η : ℝ} {m j : ℕ}

theorem tilt_le_of_hull (h : Height k ⊤) (x : X.Over k ⊤) (o : M.Over k ⊤) (p : 0 < μ) (C0 : 0 < C) (m0 : 0 < m) (full : (1 - θ) * μ ≤ M.hull k μ)
    (few : (C + 1) * ((X * M).hull k (μ * C) / (μ * C)) < C * (M.hull k (μ * C) / (μ * C)) + θ) : h.tilt X 1 ≤ h.tilt M 1 + 2 * ((m + 2) * θ + (m : ℝ)⁻¹) := by
  have row {X : Sys Ω} (x : X.Over k ⊤) : ∃ Q S, Sys.Over Q k k ∧ Rep k (X * Q) S ∧ 1 ∈ S ∧ h.tilt (X * Q) 1 = h.tilt X 1 := by
    obtain ⟨m, l⟩ := exists_nat_one_div_lt x.pos
    have p : 0 < 1 / (m + 1) / X.rank := div_pos (by positivity) x.pos
    obtain ⟨e, -, r⟩ := exists_idempotent (Op k.lin) p.le ((div_le_one x.pos).2 l.le)
    obtain ⟨Q, c, r⟩ : ∃ Q : Ω.Sub Unit, k Q ∧ rk Q = 1 / (m + 1) / X.rank := ⟨_, Volume.const_range k e, by simp [r]⟩
    have q : (sys Q ⊥).Over k k := Sys.over_sys.2 ⟨c, k.bot, by simpa [r] using p⟩
    obtain ⟨S, a, b⟩ := Volume.exists_rep_of_rank (x.mul q.top) (m := m + 1) (by simp [r, mul_div_cancel₀, x.pos.ne'])
    exact ⟨_, S, q, a, b, h.tilt_mul_const (Exact.rich k) x c (fun z => p.ne (by rw [← r, z, rk_bot])) zero_le_one⟩
  obtain ⟨Q, N, q, r, one, e⟩ := row x; obtain ⟨Q', A, q', r', one', e'⟩ := row o
  obtain ⟨g, sep⟩ := Volume.exists_sep N A
  replace r := r.copy g; replace one : 1 ∈ g • N := Finset.mem_smul_finset.2 ⟨1, one, smul_one g⟩
  generalize g • N = N at r one sep
  have tail {X Q : Sys Ω} {S Λ} (x : X.Over k ⊤) (q : Q.Over k k) (r : Rep k (X * Q) S) (one : 1 ∈ S) (p : 0 < Λ) : Variety.excess (Op k.lin) Λ (S : Set (Op Ω)) ∅ = X.hull k Λ / Λ := by
    rw [← Volume.tail, r.tail_eq p, Volume.tail_one one, one_mul, Sys.hull_mul_const (Exact.rich k) x.source q p.le]
  rw [← e, ← e']
  refine tilt_le_of_frac (frac_of_excess sep one' p m0 ?_ (by rwa [tail o q' r' one' p, le_div_iff₀ p])) r r' one one' h
  have := Variety.excess_add_le (K := Op k.lin) p C0 ((N : Set (Op Ω)) * (A : Set (Op Ω))) A
  rw [Set.union_eq_right.2 (Set.subset_mul_right _ one), tail o q' r' one' (mul_pos p C0), ← Finset.coe_mul,
    tail (x.mul o) (q.mul q') (mul_mul_mul_comm X Q M Q' ▸ r.mul r' sep) (by simpa using Finset.mul_mem_mul one one') (mul_pos p C0), Finset.coe_mul] at this
  linarith

theorem tilt_le_of_covers (h : Height k ⊤) (x : X.Over k ⊤) (y : Y.Over k ⊤) (o : M.Over k ⊤) (c : Sys.Covers k η Y X) (p : 0 < μ) (C0 : 0 < C) (m0 : 0 < m) (d0 : 0 < δ)
    (full : (1 - δ) * μ ≤ M.hull k μ) (few : (Y ^ j * M).hull k (C * μ) ≤ δ * (C * μ)) (big : C < j) (small : (C + 1) * η < δ) :
    h.tilt X 1 ≤ h.tilt M 1 + 2 * j * h.tilt Y 1 + 2 * ((m + 2) * (3 * δ) + (m : ℝ)⁻¹) := by
  have z := mul_pos p C0
  let a (i : ℕ) := (Y ^ i * M).hull k (μ * C) / (μ * C)
  have top {i} (l : i ≤ j) : a i ≤ δ := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [mul_comm C, pow_add, mul_right_comm] at few
    exact (div_le_iff₀ z).2 ((Sys.hull_le_mul (Exact.rich k) ((y.pow i).mul o).source (y.pow r) z.le).trans few)
  obtain ⟨i, l, step⟩ : ∃ i ∈ Finset.range j, C * (a (i + 1) - a i) < δ := Finset.exists_lt_of_sum_lt <| by
    have : 0 ≤ a 0 := div_nonneg (Sys.hull_nonneg z.le) z.le
    rw [← Finset.mul_sum, Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; nlinarith [top le_rfl]
  rw [Finset.mem_range] at l
  have pow (i : ℕ) : h.tilt (Y ^ i * M) 1 ≤ h.tilt M 1 + 2 * i * h.tilt Y 1 := by
    induction i with
    | zero => simp
    | succ i ih => grw [pow_succ, mul_right_comm, h.tilt_mul_le_two ((y.pow i).mul o) y zero_le_one, ih]; push_cast; linarith
  have next : (X * (Y ^ i * M)).hull k (μ * C) / (μ * C) ≤ a (i + 1) + η := by
    grw [c _ ((y.pow i).mul o) _ z.le, add_div, mul_div_cancel_right₀ _ z.ne', ← mul_assoc, ← pow_succ']
  have := h.tilt_nonneg Y zero_le_one
  refine (tilt_le_of_hull (θ := 3 * δ) h x ((y.pow i).mul o) p C0 m0 ?_ ?_).trans (by grw [pow, l.le])
  · grw [mul_comm _ M, ← Sys.hull_le_mul (Exact.rich k) o.source (y.pow i) p.le, ← full]; gcongr; linarith
  · grw [next]; change _ < C * a i + _; linarith [top l]

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {δ : ℝ} (two : 2 ≤ frank n) (𝓖 : Setting L n) (s : FarHeightComposite L n)
  (neutral : ∀ {ι : Type} [Finite ι] {X : (Sht (matrices L) n).Sub ι}, Dense.legFunctions _ n X → Neutral (s.emb X))

@[reducible] def groundHeight : Maass.Height (ground 𝓖).k ⊤ := ⟨s.world, s.emb.toPartialFieldEmb ⊤, le_top, neutral⟩

include two in
theorem exists_tilt_le (p : 0 < δ) : ∃ η > 0, ∀ X, ((ground 𝓖).fibre 𝓖).Tiny η X → (groundHeight 𝓖 s neutral).tilt X 1 ≤ δ := by
  classical
  obtain ⟨𝓖', le⟩ := Setting.exists_large two (insert s 𝓖.sights)
  have q : 0 < δ / 8 := by positivity
  obtain ⟨m, l⟩ := exists_nat_one_div_lt q
  obtain ⟨ε, e0, e1⟩ := exists_pos_mul_lt q (3 * (m + 3))
  obtain ⟨T, T0, _, C, C0, rays⟩ := hasRays (fun _ : Unit => 𝓖'.factor) ε e0 _ q 1
  obtain ⟨j, big⟩ := exists_nat_gt C
  have small (a : ℝ) {b : ℝ} (z : 0 < b) : ∀ᶠ η : ℝ in 𝓝 0, a * η < b := ((continuous_const_mul a).tendsto' 0 0 (mul_zero _)).eventually_lt_const z
  obtain ⟨η, z, l₁, l₂, l₃⟩ := ((small (2 * j * max T 1) one_pos).and ((small (2 * (C + 1)) e0).and (small (2 * j) q))).exists_gt
  obtain ⟨η', z', covers⟩ := FormsAsCovers.Blur.True.exists_covers ((Finset.subset_insert ..).trans le) z
  refine ⟨_, lt_min z z', fun X ⟨x, N, h, c⟩ => ?_⟩
  obtain ⟨Y, ⟨y, tilt⟩, c'⟩ := covers (N ()) (h ()).1 ((h ()).2.trans (min_le_right ..))
  have id (X : Sys (Sht (matrices L) n)) : sysMap (.id _) X = X := X.sys_source
  replace c' := c' (k := (ground 𝓖).k) (σ := .id _) fun m => (ground 𝓖).const m
  rw [id, id] at c'; rw [FormsAsCovers.Blur.True.Ground.prod_eq] at c
  obtain ⟨μ, one, r, V, o, last, many, size, few⟩ := rays ((ground 𝓖).fibre 𝓖') (Exact.rich _) (fun _ => Y ^ j) fun _ => ⟨y.pow j, by
    have := (FarHeightComposite.heights 𝓖'.sights).tilt_prod_le (A := .range j) (fun _ _ => y) T0.le
    rw [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    refine this.trans ?_
    grw [Sizes.tilt_le_max _ Y T0.le, tilt]; linarith⟩
  simp only [FormsAsCovers.Blur.True.Ground.prod_eq] at many few
  have up {X : Sys (Sht (matrices L) n)} (x : X.Over (Sht.consts _ n) ⊤) : X.Over (ground 𝓖).k ⊤ := x.mono (ground 𝓖).const le_rfl
  have all (f : ℕ → ℕ) : Sys.Over ((∏ l ∈ Finset.range r, V (f l) ^ 2 ^ f l) ()) (ground 𝓖).k ⊤ := by
    rw [Finset.prod_apply]; exact .prod fun l _ => (up (o _ ())).pow _
  have lt (X) : (groundHeight 𝓖 s neutral).tilt X 1 ≤ (FarHeightComposite.heights 𝓖'.sights).tilt X 1 :=
    Sizes.le_tilt _ (FarHeightComposite.mem_heights (le (Finset.mem_insert_self ..))) X zero_le_one
  have p0 := one_pos.trans_le one
  refine (tilt_le_of_covers _ x (up y) (all fun l => l) (c'.trans (c.mono (min_le_left ..))) p0 C0 m.succ_pos e0 ?_ few big (by linarith)).trans ?_
  · rw [← mul_one (Finset.prod ..), ← one_pow (M := Unit → _) (2 ^ r), ← last r le_rfl, ← Finset.prod_range_succ fun l => V l ^ 2 ^ l, Finset.prod_range_succ', mul_comm (Finset.prod ..)]
    simp only [pow_zero, pow_one]
    exact le_trans (by simpa using many 0) (Sys.hull_le_mul (Exact.rich _) (up (o 0 ())).source (all (· + 1)) p0.le)
  · have := (lt _).trans ((size ()).le zero_le_one)
    grw [lt Y, tilt]; rw [one_div] at l; push_cast; linarith

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {ι : Type} [Fintype ι] (a : ι → Op Ω)

theorem emb_null (φ : SitedFieldEmbedding Ω Ω) : φ (Op.null fun _ : Unit => a) = Op.null fun (_ : Unit) i => OpHom.ofFEmb φ (a i) := by simp [Op.null]

theorem rels_toMap : Lower.rels (toMap <| a ·) = Op.null fun _ : Unit => a := by
  ext x; conv_rhs => rw [← funext fun i => ofMap_toMap (a i)]
  simp [-ofMap_toMap, funext_iff, Unique.forall_iff]

theorem excess_null_eq_one (one : 1 ∈ Set.range a) : exc ⊤ (Op.null fun _ : Unit => a) = 1 := by
  classical
  obtain ⟨i, e⟩ := one
  rw [← rels_toMap, Lower.rels, ← Lin.Map.rk_image]
  refine (congrArg rk (top_unique fun v _ => Lin.Map.mem_image.2 ⟨Pi.single i (v ()), by simp, ?_⟩)).trans (by simp)
  simp only [Lin.Map.sum_apply]; rw [Finset.sum_eq_single i] <;> simp +contextual [e, Function.comp_def, ← Pi.zero_def]

end

include two neutral in
theorem exists_hasSize_null (p : 0 < δ) : ∃ c > 0, ∀ t > 0, ∀ (ι : Type) [Fintype ι] (row : ι → _), Sized 𝓖 c t (.range row) →
    HasSize (s.emb (Op.null fun _ : Unit => row)) (t * δ) δ := by
  obtain ⟨c, c0, h⟩ := exists_tilt_le two 𝓖 s neutral p
  refine ⟨c, c0, fun t z ι _ row ⟨X, A, r, one, sub, tiny⟩ => ?_⟩
  classical
  replace h := h X tiny
  rw [← Lower.sys_tiltedCostHeight _ zero_le_one rfl, cost_sys_eq_rels_of_rep r one] at h
  replace h := (Lower.Generates.cost_rels_le_of_generates (g' := fun i => toMap (flow t⁻¹ (row i))) ⟨fun i a => toMap (Variety.emb (Op (ground 𝓖).k.lin) _
    (if a = (⟨_, sub ⟨_, ⟨i, rfl⟩, rfl⟩⟩ : A) then 1 else 0)), fun _ _ => const_toMap _, fun i => by simp [apply_ite]⟩ _).trans h
  have e : Lower.rels (fun i => toMap (flow t⁻¹ (row i))) = Sht.flow _ n t⁻¹.log (Op.null fun _ : Unit => row) := (rels_toMap _).trans (emb_null ..).symm
  rw [e] at h
  rw [← s.isFar.hasSize_flow t⁻¹.log, Real.exp_log (inv_pos.2 z), inv_mul_cancel_left₀ z.ne']
  simpa using hasSize_tiltHt (abs_pos.2 one_ne_zero) h

end FormsAsCovers.Blur.Thick.Lines
