import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.Defs
import Gln.GaussianModel.AllRanks.Growth.FirstFamily

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open Grand Grand.Mirror GaussianFoundations.Galois Maass Filter Topology Finset 𝔸 FormsAsCovers.Blur.Gauss Matrix
open GaussianFoundations hiding Spot
open Far hiding res
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {p : Nat.Primes} {𝕜 : Residue (matrices L) p} {ε : ℝ} {A B : (Sht (matrices L) n).Sub ι}
  {f f' : FarPoint n → L.Sub ι}

abbrev below (x : Centre n 𝕜) : FarModel 𝕜.k n := 𝕜.farModel x.g (integerLift x.red) x.scale
abbrev code (f : FarPoint n → L.Sub ι) (x : Centre n 𝕜) : 𝕜.k.Sub ι := 𝕜.codeValue x.scale (f x.1)

variable (L n) in
structure Twin where
  {p : Nat.Primes}
  {𝕜 : Residue (matrices L) p}
  (x y : Centre n 𝕜)
  lattice : x.g = y.g
  scale : x.scale = y.scale
  red : ∃ u : ZMod p, u ≠ 0 ∧ x.red = u • y.red

abbrev Twin.self (x : Centre n 𝕜) : Twin L n := ⟨x, x, rfl, rfl, 1, one_ne_zero, (one_smul ..).symm⟩

variable (L n) in
def twinFilter : Filter (Twin L n) := ⨅ d, 𝓟 {t | t.y.Meets d}

theorem eventually_twinFilter {P : Twin L n → Prop} : (∀ᶠ t in twinFilter L n, P t) ↔ ∃ d, ∀ t : Twin L n, t.y.Meets d → P t := by
  simpa [twinFilter] using (hasBasis_iInf_principal (s := fun d => {t : Twin L n | t.y.Meets d}) fun a b =>
    (exists_ge_ge a b).imp fun _ h => ⟨fun _ => h.1 _ _ _, fun _ => h.2 _ _ _⟩).eventually_iff (q := P)

theorem tendsto_pairs_cofinite_prod_recedingFilter : Tendsto (fun t => (t.p, t.y.g)) (twinFilter L n) (cofinite ×ˢ recedingFilter n) := fun S m =>
  eventually_twinFilter.2 ⟨{ (Classical.arbitrary (GenericityCondition L n)) with S := S, mem := m }, fun _ h => h.far⟩

theorem tendsto_value_below_genericCount (s : FarTest L n) : Tendsto (fun t => s.value t.𝕜.neutral (below t.y)) (twinFilter L n) (𝓝 (genericCount (matrices L) s)) := Metric.tendsto_nhds.2 fun ε z => by
  obtain ⟨c, gen, val⟩ := exists_code_eq s
  filter_upwards [tendsto_pairs_cofinite_prod_recedingFilter.eventually (eventually_le_value s (half_pos z)),
    eventually_twinFilter.2 ⟨⟨c, ∅, isCompact_empty, _, univ_mem, _, half_pos z⟩, fun _ h => h.le⟩] with t a b
  rw [gen, val] at b
  exact abs_lt.2 ⟨by linarith [a _ t.y rfl], by linarith⟩

theorem eventually_alike_below_pointModel (S : Finset (Cond n)) : ∀ᶠ t in twinFilter L n, ∀ w, Alike (fun l : S => below t.y w l) fun l => t.𝕜.pointModel t.x.1 t.x.scale w l := by
  filter_upwards [tendsto_pairs_cofinite_prod_recedingFilter.fst.eventually (eventually_all.2 fun l : S => eventually_isLow_of_compact l.1.1.hasCompactSupport)]
  rintro @⟨p, 𝕜, x, y, g, s, u, ne, e⟩ h w
  have low (l : S) : Contact.Low p x.g l := fun t k => h l _ t x.integral (subset_tsupport _ (mem_vectors.1 k))
  simp only [below, ← g, ← s]
  refine (Gauss.alike_smul 𝕜 (β := integerLift x.red) x.pos ne (by simp [e]) w low).trans ?_
  have z := mul_pos x.pos (mul_pos w.2 (density_pos x.g))
  have e (k : ℕ) : (x.model (matrices L)).scale ((p : ℕ) ^ k * x.scale).log w = x.frame ((levels (matrices L)).frame ((p : ℕ) ^ k * (x.scale * (w * density x.g)))).toActs w := by
    rw [FarPoint.model_scale, Real.exp_log (mul_pos (pow_pos (Nat.cast_pos.2 p.2.pos) _) x.pos), mul_assoc]
  simp only [Residue.pointModel, e, FarPoint.frame, Residue.farModel]
  exact 𝕜.alike_lim _ _ z (by rw [mul_left_comm, Ordinary.Levels.scale_width _ z]) _ _ _ fun s t k => ⟨𝕜.norm_natCast_le _, has_site (by simpa using x.has) (low s t k)⟩

theorem tendsto_value_pointModel_genericCount (s : FarTest L n) : Tendsto (fun t => s.value t.𝕜.neutral (t.𝕜.pointModel t.x.1 t.x.scale)) (twinFilter L n) (𝓝 (genericCount (matrices L) s)) := by
  classical
  exact (tendsto_value_below_genericCount s).congr' ((eventually_alike_below_pointModel (univ.image s.label)).mono fun t h =>
    (SameCounts.of_alike t.𝕜.neutral h ⟨⟨s.Slots, s.Frames, s.frame, s.kind, fun a => ⟨s.label a, by simp⟩⟩, s.coeff⟩).symm)

theorem tendsto_pairs_generic : Tendsto (·.x.1) (twinFilter L n) (generic (matrices L) n) := by
  have far : Tendsto (·.x.g) (twinFilter L n) (recedingFilter n) := tendsto_pairs_cofinite_prod_recedingFilter.snd.congr (·.lattice.symm)
  refine (tendsto_generic_iff _).2 ⟨far, .of_forall (·.x.linear), fun K k => ?_, fun s ε z => ?_⟩
  · filter_upwards [eventually_twinFilter.2 ⟨{ (Classical.arbitrary (GenericityCondition L n)) with K := K, compact := k }, fun _ h => h.inj⟩,
      tendsto_pairs_cofinite_prod_recedingFilter.fst.eventually (eventually_isLow_of_compact k)] with t inj low a u b v e
    have r {s} m := has_site (𝕜 := t.𝕜) (x := t.x.1) (α := integerLift t.x.red) (by simpa using t.x.has) (low _ s t.x.integral m)
    obtain ⟨c, ne, eq⟩ := t.red
    refine inj (t.lattice ▸ u) (t.lattice ▸ v) ?_
    have k := has_unique (r u) (e ▸ r v)
    rw [res_ints_eq_dotProduct (low _ a t.x.integral u), res_ints_eq_dotProduct (low _ b t.x.integral v)] at k ⊢
    simpa [eq, ne] using k
  filter_upwards [((tendsto_value_pointModel_genericCount s).sub ((tendsto_leastCount _ s).comp (tendsto_stableRecedingFilter.2 ⟨far, .of_forall (·.x.linear.stable)⟩))).eventually_le_const ((sub_self _).trans_lt z)] with t l
  exact (t.𝕜.count_le_pointModel _ _ s).trans (sub_le_iff_le_add'.1 l)

theorem eventually_gap_code_le (v : Sht.HasValues A f) {e} (l : Sht.gap A e < ε) : ∀ᶠ t in twinFilter L n, e.gap t.𝕜.neutral (below t.y) (code f t.x) ≤ ε := by
  classical
  have d (s : FarTest L n) := (tendsto_value_pointModel_genericCount s).sub ((tendsto_count _ s).comp tendsto_pairs_generic)
  filter_upwards [(((v.tendsto e).comp tendsto_pairs_generic).add ((d e.domain).add (d e.kernel))).eventually_le_const (u := ε) (by simpa), eventually_alike_below_pointModel (univ.image e.label)] with t l h
  exact (Formula.gap_eq_of_alike (Λ := univ.image e.label) t.𝕜.neutral ⟨⟨e.Slots, e.Frames, e.frame, e.kind, fun a => ⟨e.label a, by simp⟩⟩, e.rel⟩ h (code f t.x)).trans_le ((t.𝕜.gap_codeValue_le _ _ v e).trans l)

theorem eventually_abs_rank_inf_code_sub_le (v : Sht.HasValues A f) (v' : Sht.HasValues B f') (z : 0 < ε) : ∀ᶠ t in twinFilter L n, |rk (code f t.x ⊓ code f' t.x) - rk (A ⊓ B)| ≤ ε := by
  have q : 0 < ε / 5 := by positivity
  obtain ⟨e, a⟩ := Sht.exists_gap_lt A q; obtain ⟨e', b⟩ := Sht.exists_gap_lt B q
  filter_upwards [eventually_gap_code_le v a, eventually_gap_code_le v' b, Metric.tendsto_nhds.1 ((tendsto_value_below_genericCount (e.inf e').domain).sub (tendsto_value_below_genericCount (e.inf e').kernel)) _ q] with t x y l
  have u := ((e.inf e').abs_rank_sub_le ..).trans ((e.gap_inf_le ..).trans (add_le_add x y))
  have w := ((e.inf e').abs_rank_sub_le ..).trans ((e.gap_inf_le ..).trans (add_le_add a.le b.le))
  simp only [Formula.rank, (universal (matrices L) n).x.isGeneric _, ← Hom.map_inf, Emb.rk_eq, abs_le, Real.dist_eq, abs_lt] at u w l ⊢
  constructor <;> linarith

theorem dist_frob {X Y : L.Sub ι} (a : intClosure L X) (b : intClosure L Y) (t) : dist (frob L t X) (frob L t Y) ≤ dist X Y := (frob L t).toPPoint.dist_le a b

structure Turns (M : Matrix (Fin n) (Fin n) ℤ) (x y : Centre n 𝕜) : Prop where
  lattice : x.g = y.g
  scale : x.scale = y.scale
  red : ∃ u : ZMod p, u ≠ 0 ∧ x.red ᵥ* M.map (↑) = u • y.red

def Mimics (M : Matrix (Fin n) (Fin n) ℤ) (h g : GL (Fin n) 𝔸) : Prop := h ∈ linearGL n ∧ ∃ (δ : GL (Fin n) ℚ) (c : ℚ), c ≠ 0 ∧ M.map (↑) = c • δ.1 ∧ h⁻¹ * g * ratGL δ = g

variable {M : Matrix (Fin n) (Fin n) ℤ} {g h : GL (Fin n) 𝔸}

theorem Mimics.spec (m : Mimics M h g) (α : Fin n → Qbar) : ∃ (δ : GL (Fin n) ℚ) (c : Qbar), c ≠ 0 ∧ α ᵥ* M.map (↑) = c • α ᵥ* δ.1.map (↑) ∧ h⁻¹ * g * ratGL δ = g := by
  obtain ⟨-, δ, c, ne, e, k⟩ := m
  refine ⟨δ, c, by simpa, ?_, k⟩
  rw [← vecMul_smul]; congr 1; ext i j; simpa using congrArg (Rat.cast (K := Qbar)) (congrFun₂ e i j)

theorem Mimics.mem (m : Mimics M h g) (s : IsStable g) {α} (a : α ∈ linearAt g) : α ᵥ* M.map (↑) ∈ linearAt g := by
  obtain ⟨δ, c, -, e, k⟩ := m.spec α
  rw [e, ← k]; exact Submodule.smul_mem _ _ ((s.mul_left (inv_mem m.1)).vecMul_mem (by rwa [linearAt_mul_left (inv_mem m.1)]) δ)

theorem has_int (𝕜 : Residue (matrices L) p) (a : ℤ) : 𝕜.Has a a := has_iff.2 (by simp)

theorem has_vecMul {α : Fin n → Qbar} {a : Fin n → ZMod p} (h : ∀ i, 𝕜.Has (α i) (a i)) (i) : 𝕜.Has ((α ᵥ* M.map (↑)) i) ((a ᵥ* M.map (↑)) i) := by
  simp only [vecMul, dotProduct, Matrix.map_apply]; exact has_sum fun j => has_mul (h j) (has_int ..)

theorem exists_turns (v : Sht.HasValues A f) (v' : Sht.HasValues B f') (M h) (z : 0 < ε) : ∃ d, ∀ {p} {𝕜 : Residue (matrices L) p} (x y : Centre n 𝕜), x.Meets d → y.Meets d →
    Mimics M h x.g → Turns M x y → |rk (code f x ⊓ code f' y) - rk (A ⊓ Sht.act _ h B)| ≤ ε := by
  have q : 0 < ε / 5 := by positivity
  obtain ⟨e, near⟩ := Sht.exists_gap_lt B q
  by_cases lin : h ∈ linearGL n; swap
  · exact ⟨Classical.arbitrary _, fun _ _ _ _ m => (lin m.1).elim⟩
  have w := hasValues_val (Sht.act _ h B)
  obtain ⟨d, all⟩ := eventually_twinFilter.1 ((eventually_abs_rank_inf_code_sub_le v w q).and ((eventually_gap_code_le v' near).and (tendsto_pairs_generic.eventually
    (((v'.tendsto e).eventually_le_const near).and ((w.tendsto (e.act h)).eventually_le_const ((Sht.gap_act B lin e).trans_lt near))))))
  refine ⟨d, fun {p 𝕜} x y a b m t => ?_⟩
  let x' : Centre n 𝕜 := ⟨⟨x.g, x.α ᵥ* M.map (↑)⟩, ⟨x.linear.stable, m.mem x.linear.stable x.linear.mem⟩, x.integral,
    fun i => .sum (s := univ) (fun j => x.α j * (M j i : Qbar)) fun j _ => (x.int j).mul (isIntegral_intCast _), _, has_vecMul x.has, x.scale, x.pos⟩
  replace a := all (.self x) a
  have c := all ⟨x', y, t.lattice, t.scale, t.red⟩ b
  have first : dist (code f' y) (code f' x') ≤ _ := (e.dist_le_gap ..).trans (add_le_add (all (.self y) b).2.1 c.2.1)
  have second : dist (code f' x') (code (val (Sht.act _ h B)) x) ≤ ε / 5 + ε / 5 := by
    refine (Spec.dist_le ..).trans (dist_ultralimit_le (.of_forall fun _ => (dist_frob (v'.mem _) (w.mem _) _).trans
      (((e.act h).dist_le_gap ..).trans (add_le_add (le_of_eq_of_le ?_ c.2.2.1) a.2.2.2))))
    obtain ⟨δ, c, ne, eq, k⟩ := m.spec x.α
    have := FarPoint.model_mul_rat (matrices L) ⟨h⁻¹ * x.g, x.α⟩ δ
    simp only [k] at this
    rw [Formula.gap_act, FarPoint.model_act]
    refine e.gap_eq_of_alike _ (fun w => ?_) _
    simpa only [FarModel.scale_zero, this, ← eq] using Growth.alike_smul (W := matrices L) (g := x.g) (α := x.α ᵥ* δ.1.map (↑)) ne 0 w
  have := (abs_rk_sub_le (code f x ⊓ code f' y) (code f x ⊓ code (val (Sht.act _ h B)) x))
  grw [dist_inf_inf, dist_self, dist_triangle _ (code f' x'), first, second] at this
  linarith [abs_sub_le (rk (code f x ⊓ code f' y)) (rk (code f x ⊓ code (val (Sht.act _ h B)) x)) (rk (A ⊓ Sht.act _ h B)), a.1]

end FormsAsCovers.Blur.Thick.Lines
