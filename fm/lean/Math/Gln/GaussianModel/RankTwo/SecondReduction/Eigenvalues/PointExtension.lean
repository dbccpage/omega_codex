import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.ValuedExtensions

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Topology
open Maass.Adic (Scalars)
open Maass.Reduction.ValuationRanks.Valuations (pol poles HasValue)
open GaussianFoundations.Nullstellensatz
open scoped ENNReal NNReal

variable {K F Ω : Lin} [Tensor K] [Tensor F] {ι κ : Type} [Finite ι] [Finite κ] {θ : ℝ}

def mapScalars (j : SitedFieldEmbedding K F) : Adic.Scalars K →+* Adic.Scalars F :=
  Adic.Scalars.lift ⟨⟨⟨fun c => j.onMap (Adic.Scalars.val c), by simp⟩, by simp⟩, by simp, by simp⟩ fun c =>
    show On ∅ (j.onMap _).graph by simpa only [Hom.map_graph] using j.on c.on_val

@[simp] theorem val_mapScalars (j : SitedFieldEmbedding K F) (c) : Adic.Scalars.val (mapScalars j c) = j.onMap (Adic.Scalars.val c) := rfl

def divided {L : Lin} (G : L.Sub (Unit ⊕ Unit)) (f : Mat ι κ) : L.Sub (ι ⊕ κ) :=
  inter fun k : κ => G.comap (.pair (.pull fun _ => .inr k) ((Mat.pull fun _ => k).comp (f.comp .fst)))

@[simp] theorem map_divided {L L' : Lin} (φ : Hom L L') (G) (f : Mat ι κ) : φ (divided G f) = divided (φ G) f := by simp [divided]

theorem divided_mem {L : Lin} {P : Class L} {G} (h : P G) (f : Mat ι κ) : P (divided G f) := P.inter fun _ => P.comap h

theorem graph_inv_smul {c : Adic.Scalars K} (n : c ≠ 0) (f : Mat ι κ) : (c⁻¹ • Lin.Map.ofMat f : K.Map ι κ).graph = divided (Adic.Scalars.val c).graph f := by
  have (x y : Unit → K.M) : Adic.Scalars.val c⁻¹ x = y ↔ Adic.Scalars.val c y = x := by
    constructor <;> rintro rfl <;> rw [← Lin.Map.mul_apply, ← map_mul] <;> simp [n]
  ext v; simp only [divided, mem_inter, mem_comap, Lin.Map.mem_graph, ← this]
  rw [show c⁻¹ • Lin.Map.ofMat f = (Reduction.ValuationRanks.Valuations.diag κ c⁻¹.val).comp (.ofMat f) from rfl]
  simp [funext_iff, Unique.forall_iff, Reduction.ValuationRanks.Valuations.diag]

variable [ValuedField K]

theorem on_scalarGraph (S t) : On S (scalarGraph t : K.Sub _) := by rw [← Prevaluation.scalarRel_unit]; exact on_scalarRel S t

section
variable [Sited Ω] (j : SitedFieldEmbedding K F) (z : Galois.Point F Ω)

def count (s : ℝ) (f : Mat ι κ) (X : F.Sub ι) : ℝ := rk ((z (X.comap .fst ⊓ divided (j (scalarGraph s)) f)).comap .inr)

def Over : Prop := ∀ {ι : Type} [Finite ι] (X Y : K.Sub ι), rk (z (j X) ⊔ z (j Y)) = rk (red X ⊔ red Y)

variable {j z}

theorem Over.rk_inf (h : Over j z) (X Y : K.Sub ι) : rk (z (j X) ⊓ z (j Y)) = rk (red X ⊓ red Y) := by
  have a := rk_sup_add_inf (z (j X)) (z (j Y)); have b := rk_sup_add_inf (red X) (red Y)
  simp only [h X Y, Spec.rk_eq, Emb.rk_eq] at a b; linarith

theorem Over.le (h : Over j z) {X Y : K.Sub ι} (l : red X ≤ red Y) : z (j X) ≤ z (j Y) :=
  inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (by simp [h.rk_inf, l]))

theorem Over.rk_comap (h : Over j z) (X : K.Sub κ) (f : Mat ι κ) : rk ((z (j X)).comap f) = rk ((red X).comap f) := by
  have e {L : Lin} [Ranked L] (X : L.Sub κ) : rk (X.comap f) = rk (X.comap .snd ⊓ relOfMat f) := by
    rw [← rk_map_eq (f := .pair (1 : Mat ι ι) f) (by simp +contextual [funext_iff])]; congr 1; ext v
    rw [← Lin.Map.graph_ofMat, mem_inf, Lin.Map.mem_graph]
    exact ⟨by rintro ⟨x, m, rfl⟩; simpa using m, fun m => ⟨fun i => v (.inl i), by simp_all, by simp_all [funext_iff]⟩⟩
  simpa [e, z.map_comap_snd, red.map_comap_snd, z.map_relOfMat, red.map_relOfMat] using h.rk_inf (X.comap .snd) (relOfMat f)

end

theorem count_prevaluation {v : Prevaluation F} {j : SitedFieldEmbedding K F} (h : ∀ s, Adic.Scalars.val (v.power s) = j.onMap (scalarMap s)) (s) (f : Mat ι κ) (X) :
    v.count s f X = count j v.point s f X := by
  rw [Prevaluation.count, graph_inv_smul (v.ne_zero s), h, ← Hom.map_graph, graph_scalarMap, Prevaluation.scalarRel_unit]; rfl

theorem count_of (s) (f : Mat ι κ) (X) : (Prevaluation.of K).count s f X = count (.id K) red s f X :=
  count_prevaluation (v := .of K) (fun s => Lin.Map.graph_injective (by rw [← Hom.map_graph]; rfl)) s f X

theorem test_eq_count (f : Mat ι κ) (X : K.Sub ι) (p : 0 < θ) : test θ f X = ∫ t in 0..1, count (.id K) red (t * θ) f X := by
  simp only [← Prevaluation.test_of f X p, Prevaluation.test, count_of]

variable [Tensor Ω] [Complete Ω] [Complete F] {j : SitedFieldEmbedding K F} {z : Galois.Point F Ω}

theorem Over.exists_valued_extension_test_eq_integral (h : Over j z) (o : ∀ {ι : Type} [Finite ι] (X : F.Sub ι), Constants.old j.range X) :
    ∃ (V : ValuedExt K) (x : Galois.Point F V.Ω), (∀ {ι : Type} [Finite ι] (X : K.Sub ι), x (j X) = V.emb X) ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X), Monotone (count j z · f X) ∧ ∀ θ > 0, test θ f (x X) = ∫ t in 0..1, count j z (t * θ) f X := by
  let u := Prevaluation.of K
  have pole (c) : pol z.toSpec (Adic.Scalars.val (mapScalars j c)) = pol red.toSpec (Adic.Scalars.val c) := by
    rw [pol, poles, val_mapScalars, ← Hom.map_graph]; exact h.rk_comap ..
  let v : Prevaluation F :=
    { Ω, point := z, const := Data.const.image j
      constants := ⟨const_isRich.image j, fun X => Constants.auxiliary_comparison (Constants.le_baseConstants_of_swaps
        (((Constants.swaps_baseConstants const_isRich.swaps).mono le_rfl fun _ _ X _ => const_compatibility X).image j)) (o X), by
          rintro ι _ _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩
          rw [h X Y, ← red_sup_const x y, red.rk_eq, ← Hom.map_sup, j.rk_eq]⟩
      power s := mapScalars j (u.power s)
      ne_zero s := (map_ne_zero _).2 (u.ne_zero s)
      mul_le s t := by rw [← map_mul, ← map_div₀, pole]; exact u.mul_le s t
      le_mul s t := by rw [← map_mul, ← map_div₀, pole]; exact u.le_mul s t
      zero p := z.eq_of_le (by
        simpa [show z _ = _ from HasValue.zero (x := z.toSpec)] using h.le ((u.zero p).trans (HasValue.zero (x := red.toSpec)).symm).le) (by simp) }
  have e {ι κ : Type} [Finite ι] [Finite κ] := count_prevaluation (ι := ι) (κ := κ) (v := v) (j := j) fun _ => rfl
  obtain ⟨A, scalar⟩ := ValuedLimits.of_prevaluations (Filter.hyperfilter ℕ) (fun _ => F) (fun _ => v) (θ := fun _ => 1) (.of_forall fun _ => one_pos)
  have t {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X θ) (p : 0 < θ) : test θ f (A.diagPoint X) = ∫ t in 0..1, count j z (t * θ) f X := by
    have := tendsto_nhds_unique (A.tendsto_test f (fun _ => X) p) tendsto_const_nhds
    exact this.trans (by simp only [Prevaluation.test, e, mul_one, v])
  refine ⟨.ofPoint (A.diagPoint.comp j.toPoint) (fun f X p => (t f (j X) _ p).trans ?_) fun s => ?_, A.diagPoint, fun _ => rfl,
    fun f X => ⟨by simpa only [e] using v.monotone_count f X, t f X⟩⟩
  · rw [test_eq_count f X p]; congr 1; ext; rw [count, count, SitedFieldEmbedding.id_apply, ← h.rk_comap]; simp
  · rw [scalar, ← Prevaluation.scalarRel_unit, ← graph_scalarMap]
    exact congrArg A.lim (funext fun _ => by rw [mul_one]; exact Hom.map_graph j.toHom)

theorem Over.exists_ext (h : Over j z) :
    ∃ (V : ValuedExt K) (x : Maass.PPoint (Constants.old j.range) V.Ω), (∀ {ι : Type} [Finite ι] (X : K.Sub ι), x (j X) = V.emb X) ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X}, Constants.old j.range X →
        Monotone (count j z · f X) ∧ ∀ θ > 0, test θ f (x X) = ∫ t in 0..1, count j z (t * θ) f X := by
  obtain ⟨E, σ, rfl, e, same⟩ := Constants.exists_extension_hasNoNewConstants IsRich.out j
  obtain ⟨V, x, k, t⟩ := Over.exists_valued_extension_test_eq_integral (j := E.j) (z := z.comp σ.toPoint) h fun X => same.range_le_of_hasNoNewConstants (.id _) ((SitedFieldEmbedding.id _).range_self X)
  obtain ⟨r, inv⟩ := σ.exists_inverse
  rw [← e]
  refine ⟨V, (x.toPPoint ⊤).comp r.toPPoint fun _ _ _ _ => trivial, fun X => (congrArg (x ·) (inv _)).trans (k X), ?_⟩
  rintro ι κ _ _ f _ ⟨X, -, rfl⟩
  have c s : count (σ.comp E.j) z s f (σ X) = count E.j (z.comp σ.toPoint) s f X := by simp [count, Point.comp]
  simp only [c]
  exact ⟨(t f X).1, fun θ p => (congrArg (fun X => test θ f (x X)) (inv X)).trans ((t f X).2 θ p)⟩

def area (g : ℝ → ℝ) : ℝ≥0∞ := ⨆ θ > 0, .ofReal (∫ s in 0..θ, g s)

theorem poleLen_eq_area {X : K.Sub (ι ⊕ κ)} {n : ℝ → ℝ} (m : Monotone n) (h : ∀ θ > 0, test θ .fst X = ∫ t in 0..1, n (t * θ)) :
    poleLen X = area fun s => Nat.card ι - n s := biSup_congr fun θ p => by
  rw [h θ p, intervalIntegral.integral_sub (by simp) m.intervalIntegrable, mul_sub, intervalIntegral.mul_integral_comp_mul_right]; simp

variable {g : ℝ → ℝ} (m : Antitone g) (pos : ∀ s, 0 ≤ g s) {δ : ℝ≥0}
include m

theorem integral_mem_Icc {s t : ℝ} (l : s ≤ t) : ∫ u in s..t, g u ∈ Set.Icc ((t - s) * g t) ((t - s) * g s) :=
  ⟨by simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) l intervalIntegrable_const m.intervalIntegrable fun _ k => m k.2,
    by simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) l m.intervalIntegrable intervalIntegrable_const fun _ k => m k.1⟩

include pos

theorem area_eq_zero : area g = 0 ↔ ∀ s > 0, g s = 0 := by
  simp only [area, ENNReal.iSup_eq_zero, ENNReal.ofReal_eq_zero]
  refine ⟨fun h s p => (pos s).antisymm' (by nlinarith [h s p, (integral_mem_Icc m p.le).1]), fun h s p => ?_⟩
  exact (intervalIntegral.integral_zero_ae (.of_forall fun u k => h u (Set.uIoc_of_le p.le ▸ k).1)).le

theorem area_le_tsum (p : 0 < δ) : area g ≤ ∑' k : ℕ, δ * ENNReal.ofReal (g (k * δ)) := iSup₂_le fun θ q => by
  obtain ⟨n, l⟩ := exists_nat_ge (θ / δ)
  refine (ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_interval le_rfl q.le ((div_le_iff₀ (by positivity)).1 l) (.of_forall pos)
    m.intervalIntegrable)).trans (le_trans ?_ (ENNReal.sum_le_tsum (.range n)))
  clear l
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (b := n * δ) m.intervalIntegrable m.intervalIntegrable]
    refine ENNReal.ofReal_add_le.trans (add_le_add ih ((ENNReal.ofReal_le_ofReal (integral_mem_Icc m (by gcongr; simp)).2).trans ?_))
    simp [add_mul]

theorem tsum_le_area (p : 0 < δ) : ∑' k : ℕ, δ * ENNReal.ofReal (g (k * δ)) ≤ area g + δ * .ofReal (g 0) := by
  rw [tsum_eq_zero_add' ENNReal.summable, add_comm]
  refine add_le_add (ENNReal.tsum_le_of_sum_range_le fun n => ?_) (by simp)
  obtain rfl | q := n.eq_zero_or_pos; · simp
  refine le_iSup₂_of_le (n * δ : ℝ) (by positivity) ?_
  clear q
  induction n with
  | zero => simp
  | succ n ih =>
    have l : (n * δ : ℝ) ≤ (n + 1 : ℕ) * δ := by gcongr; simp
    rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (b := n * δ) m.intervalIntegrable m.intervalIntegrable,
      ENNReal.ofReal_add (intervalIntegral.integral_nonneg (by positivity) fun s _ => pos s) (intervalIntegral.integral_nonneg l fun s _ => pos s)]
    exact add_le_add ih (le_trans (by simp [add_mul]) (ENNReal.ofReal_le_ofReal (integral_mem_Icc m l).1))

end RankTwoForms.Eigen
