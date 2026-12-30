import Gln.GaussianModel.Foundations.Existence.Flags.Barycentre
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.SturmLargeNumbers

noncomputable section

namespace SteinbergRankThree.Smooth
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Set MeasureTheory Coordinates
open GaussianFoundations.Flag (ind pair)
open GaussianFoundations.Existence.Flags (bary Random samples avg)

variable {K : Lin} [Tensor K] [Complete K] {T : Type*} [MeasurableSpace T] (μ : Measure T) {X Y : T → K.Sub Unit} {u u' : Label K ℝ}
  {C : Class K} {R : Set Site} {δ ε : ℝ}

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

theorem dist_ind (A B : α) : dist (ind A) (ind B) = dist A B := by
  have e : ind A ⊓ ind B = ind (A ⊓ B) := GaussianFoundations.Flag.ext fun t => show ind A t ⊓ ind B t = _ by
    simp only [GaussianFoundations.Flag.ind_apply]; split_ifs <;> simp
  rw [GaussianFoundations.Flag.dist_eq_inf, e, dist_eq_rk]; simp only [GaussianFoundations.Flag.mean_ind]; linarith [rk_sup_add_inf A B]

theorem random {X : T → α} (m : StronglyMeasurable X) : Random (fun t => ind (X t)) 0 1 :=
  ⟨(Isometry.of_dist_eq dist_ind).continuous.comp_stronglyMeasurable m, fun _ => Shadow.lawSupportedIn_ind _⟩

end

def centre (X : T → K.Sub Unit) : GaussianFoundations.Flag (K.Sub Unit) := bary μ fun t => ind (X t)

def mean (u : Label K ℝ) (X : T → K.Sub Unit) : K.Sub Unit := u.integral (centre μ X)

structure Averages (u : Label K ℝ) (R : Set Site) (X : T → K.Sub Unit) : Prop where
  uniform : u.IsUniform
  label : u.In (On R)
  measurable : StronglyMeasurable X
  off (t) : On Rᶜ (X t)

theorem exists_lift (m : StronglyMeasurable X) (x : ∀ t, C (X t)) : ∃ Z : T → C.lin.Sub Unit, StronglyMeasurable Z ∧ (fun t => C.emb (Z t)) = X :=
  ⟨fun t => C.toLin _ (x t), (Isometry.of_dist_eq fun A B : C.lin.Sub Unit => C.emb.dist_eq A B).isEmbedding |> Embedding.comp_stronglyMeasurable_iff |>.1 m, rfl⟩

theorem measurable_map (φ : PartialRankEmbedding C K) (m : StronglyMeasurable X) (x : ∀ t, C (X t)) : StronglyMeasurable fun t => φ (X t) := by
  obtain ⟨Z, z, rfl⟩ := exists_lift m x
  exact (Isometry.of_dist_eq fun A B : C.lin.Sub Unit => φ.toEmb.dist_eq A B).continuous.comp_stronglyMeasurable z

theorem exists_slots (w : u.IsUniform) (n : ℕ) [NeZero n] {Z : ℕ → K.Sub Unit} (z : ∀ j, u.Off (Z j)) :
    ∃ (f : ℝ → Fin n) (m : _), (∀ k, rk (u.partition f m k) = (n : ℝ)⁻¹) ∧
      u.HasIntegral ⇑((n : ℝ)⁻¹ • sortedFlag Z n) ((u.partition f m).mix fun k => sorted Z n (k + 1)) := by
  have pn : (0 : ℝ) < n := Nat.cast_pos.2 n.pos_of_neZero
  have m (k) := (measurable_from_nat (f := Fin.ofNat n)).comp (measurable_const_mul (n : ℝ)).nat_floor (.singleton k)
  refine ⟨fun t => Fin.ofNat n ⌊n * t⌋₊, m, fun k => (u.rk_eq (m k)).trans ?_, ?_⟩
  · rw [w, ← restrict_Ico_eq_restrict_Ioc, measureReal_restrict_apply (m k), show _ ∩ _ = Ico (k / n : ℝ) ((k + 1) / n) from ?_]
    · simp [add_div]
    have l : (k + 1 : ℝ) ≤ n := mod_cast k.2
    ext t
    simp only [mem_inter_iff, mem_preimage, Function.comp, mem_singleton_iff, Fin.ext_iff, Fin.val_ofNat, mem_Ico, div_le_iff₀' pn, lt_div_iff₀' pn]
    refine ⟨fun ⟨e, a, b⟩ => ?_, fun h => ?_⟩
    · rwa [Nat.mod_eq_of_lt ((Nat.floor_lt (by positivity)).2 (mul_lt_of_lt_one_right pn b)), Nat.floor_eq_iff (by positivity)] at e
    · have a := k.1.cast_nonneg.trans h.1
      exact ⟨by rw [(Nat.floor_eq_iff a).2 h, Nat.mod_eq_of_lt k.2], by nlinarith, by nlinarith⟩
  have a (r) : u.Off (sorted Z n r) := sorted_induction (u.Off ·) (Class.top _) (Class.bot _) (Class.sup _) (Class.inf _) (fun j _ => z j) _
  set y := (n : ℝ)⁻¹ • sortedFlag Z n
  have e (t) : y t = sorted Z n ⌈n * t⌉₊ := by simp [y, GaussianFoundations.Flag.smul_apply _ (inv_pos.2 pn), sortedFlag_apply, mul_comm]
  have h := Label.hasIntegral_flag (u := u) (y := y) fun t => e t ▸ a _
  rwa [(Label.hasIntegral_mix _ _ fun _ => a _).eq_iff h |>.2]
  have z : ∀ᵐ t ∂u.law, t ∉ range fun k : ℕ => (k / n : ℝ) := w ▸ ae_restrict_of_ae ((countable_range _).ae_notMem _)
  filter_upwards [w.ae_mem, z] with t m z
  have q := (mul_pos pn m.1).le
  rw [e, Fin.val_ofNat, Nat.mod_eq_of_lt ((Nat.floor_lt q).2 (mul_lt_of_lt_one_right pn m.2))]
  congr 1
  exact le_antisymm (Nat.lt_ceil.2 ((Nat.floor_le q).lt_of_ne fun h => z ⟨⌊n * t⌋₊, by simp [h, pn.ne']⟩)) (Nat.ceil_le_floor_add_one _)

omit [MeasurableSpace T] in
theorem exists_samples_eq {p : K.Sub Unit → Prop} {A} (a : p A) {n : ℕ} (l : Fin n → T) (h : ∀ i, p (X (l i))) :
    ∃ Z : ℕ → K.Sub Unit, (∀ j, p (Z j)) ∧ samples (fun t => ind (X t)) l = sortedFlag Z n := by
  induction n with
  | zero => exact ⟨fun _ => A, fun _ => a, GaussianFoundations.Flag.ext fun t => by simp [sortedFlag, GaussianFoundations.Flag.ind_apply, GaussianFoundations.Flag.zero_apply]⟩
  | succ n i =>
    obtain ⟨Z, z, e⟩ := i (l ·.succ) fun _ => h _
    refine ⟨fun j => if j < n then Z j else X (l 0), by grind, ?_⟩
    rw [Existence.Flags.samples_succ, e, sortedFlag, add_comm]; simp only [lt_irrefl, ↓reduceIte]
    congr 1
    exact GaussianFoundations.Flag.ext fun t => by rw [sortedFlag_apply, sortedFlag_apply]; exact sorted_congr (by grind) _

variable [IsProbabilityMeasure μ]

theorem centre_mem (c : C.Closed) (m : StronglyMeasurable X) (x : ∀ t, C (X t)) : ∀ s, C (centre μ X s) :=
  (random m).in_bary (GaussianFoundations.Flag.isLat_class C) (c _) fun t => (GaussianFoundations.Flag.isLat_class C).ind (x t)

theorem map_centre (φ : PartialRankEmbedding C K) (c : C.Closed) (m : StronglyMeasurable X) (x : ∀ t, C (X t)) (s) :
    φ (centre μ X s) = centre μ (fun t => φ (X t)) s := by
  have := C.complete_lin c
  obtain ⟨Z, z, rfl⟩ := exists_lift m x
  have e (j : Emb C.lin K) : j (bary μ (fun t => ind (Z t)) s) = centre μ (fun t => j (Z t)) s := by
    simpa [centre] using DFunLike.congr_fun ((random z).map_bary (μ := μ) (GaussianFoundations.Flag.Map.isEmb_ofEmb j)) s
  rw [← e]; exact e φ.toEmb

theorem dist_centre_sq_le (x : StronglyMeasurable X) (y : StronglyMeasurable Y)
    (h : ∀ f : K.Sub Unit → ℝ, Continuous f → (∀ A, f A ∈ Icc 0 1) → ∫ t, f (X t) ∂μ ≤ ∫ t, f (Y t) ∂μ + δ) :
    dist (centre μ X) (centre μ Y) ^ 2 ≤ 2 * δ := by
  have b {z : GaussianFoundations.Flag (K.Sub Unit)} (s : z.LawSupportedIn (Icc 0 1)) (A) : z.meanOn A ∈ Icc 0 1 :=
    ⟨by simpa using (supermodular_meanOn s).ge (bot_le (a := A)),
      le_trans (b := rk A) (by simpa using (supermodular_meanOn s).le (bot_le (a := A))) (by simpa using rk_mono (le_top (a := A)))⟩
  replace x := random x; replace y := random y
  have p := h _ (centre μ X).continuous_meanOn (b x.lawSupportedIn_barycentre)
  have q := h (1 - (centre μ Y).meanOn ·) (by fun_prop) fun A => Icc.one_sub_mem (b y.lawSupportedIn_barycentre A)
  rw [integral_sub (integrable_const _), integral_sub (integrable_const _)] at q
  · have r := And.intro (x.pair_le (μ := μ) (y.bdd_bary (μ := μ))) (y.pair_le (μ := μ) (x.bdd_bary (μ := μ)))
    have s := And.intro (x.pair_bary (μ := μ)) (y.pair_bary (μ := μ))
    simp only [GaussianFoundations.Flag.pair_comm (ind _), GaussianFoundations.Flag.pair_ind] at r s
    refine (GaussianFoundations.Flag.dist_sq_le ..).trans ?_
    rw [show rk (⊤ : K.Sub Unit) = 1 by simp, one_mul, GaussianFoundations.Flag.d2_sq]
    have := (centre μ X).pair_comm (centre μ Y)
    unfold centre at *
    linarith [r.1, r.2, s.1, s.2]
  · simpa only [GaussianFoundations.Flag.pair_comm (ind _), GaussianFoundations.Flag.pair_ind] using! y.integrable_pair (μ := μ) (y.bdd_bary (μ := μ))
  · simpa only [GaussianFoundations.Flag.pair_comm (ind _), GaussianFoundations.Flag.pair_ind] using! x.integrable_pair (μ := μ) (y.bdd_bary (μ := μ))

namespace Averages
variable (h : Averages u R X)
include h

theorem hasIntegral : u.HasIntegral (centre μ X) (mean μ u X) :=
  Label.hasIntegral_flag fun s => h.label.off (centre_mem μ (On.closed _) h.measurable h.off s)

theorem mem (c : C.Closed) (l : u.In C) (x : ∀ t, C (X t)) : C (mean μ u X) := (h.hasIntegral μ).mem c l (centre_mem μ c h.measurable x)

theorem dist_eq (k : Averages u R Y) : dist (mean μ u X) (mean μ u Y) = dist (centre μ X) (centre μ Y) :=
  h.uniform.dist_eq_dist (h.hasIntegral μ) (k.hasIntegral μ) (random h.measurable).lawSupportedIn_barycentre (random k.measurable).lawSupportedIn_barycentre

theorem dist_le (k : Averages u R Y) (l : ∀ᵐ t ∂μ, dist (X t) (Y t) ≤ ε) : dist (mean μ u X) (mean μ u Y) ≤ ε := by
  rw [h.dist_eq μ k]
  refine ((random h.measurable).dist_bary_le (random k.measurable)).trans ?_
  simpa [dist_ind] using integral_mono_of_nonneg (.of_forall fun _ => dist_nonneg) (integrable_const ε) l

theorem dist_const_le {A} (o : On Rᶜ A) (l : ∀ᵐ t ∂μ, dist (X t) A ≤ ε) : dist (mean μ u X) A ≤ ε := by
  have k : Averages u R fun _ : T => A := ⟨h.uniform, h.label, stronglyMeasurable_const, fun _ => o⟩
  refine le_of_eq_of_le (congrArg _ (h.uniform.eq (Label.hasIntegral_on h.label o) (k.hasIntegral μ) fun t m => ?_)) (h.dist_le μ k l)
  simp [centre, Existence.Flags.bary_const, GaussianFoundations.Flag.ind_apply, m.1.not_ge, m.2.le]

theorem map (φ : PartialRankEmbedding C K) (c : C.Closed) (l : u.In C) (x : ∀ t, C (X t)) (e : ∀ V, φ (u V) = u' V) (r : u'.In (On R))
    (o : ∀ t, On Rᶜ (φ (X t))) : Averages u' R (fun t => φ (X t)) ∧ φ (mean μ u X) = mean μ u' fun t => φ (X t) := by
  have w : u'.law = u.law := Label.law_eq_of_rk_eq fun V => e V ▸ φ.rk_eq (l V)
  have k : Averages u' R fun t => φ (X t) := ⟨w.trans h.uniform, r, measurable_map φ h.measurable x, o⟩
  have a := centre_mem μ c h.measurable x; have b := map_centre μ φ c h.measurable x
  exact ⟨k, ((h.hasIntegral μ).of_mix φ.lipschitzOn l a (h.mem μ c l x) w (fun s => b s ▸ (k.hasIntegral μ).off s) fun _ _ _ _ =>
    φ.map_mix l.partition (fun _ => e _) fun _ => a _).unique (k.hasIntegral μ) b⟩

theorem exists_sorted {p : K.Sub Unit → Prop} (a : ∀ᵐ t ∂μ, p (X t)) (e : 0 < ε) :
    ∃ (n : ℕ) (_ : NeZero n) (f : ℝ → Fin n) (m : _) (Z : ℕ → K.Sub Unit), (∀ k, rk (u.partition f m k) = (n : ℝ)⁻¹) ∧ (∀ j, p (Z j) ∧ On Rᶜ (Z j)) ∧
      dist ((u.partition f m).mix fun k => sorted Z n (k + 1)) (mean μ u X) ≤ ε := by
  have r := random h.measurable
  obtain ⟨n, q, d⟩ := ((eventually_gt_atTop 0).and ((r.tendsto_dist (μ := μ) (centre μ X)).eventually_lt_const (u := ε) (by simpa [centre]))).exists
  have b : ∀ᵐ l : Fin n → T ∂Measure.pi fun _ => μ, ∀ i, p (X (l i)) :=
    eventually_all.2 fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ => μ) (i := i)).eventually a
  obtain ⟨l, b, i⟩ := exists_notMem_null_le_integral ((r.avg q).integrable_dist (μ := .pi fun _ => μ) (centre μ X)) b
  obtain ⟨t, a⟩ := a.exists
  obtain ⟨Z, z, s⟩ := exists_samples_eq (p := fun A => p A ∧ On Rᶜ A) ⟨a, h.off t⟩ l fun i => ⟨not_not.1 b i, h.off _⟩
  have := NeZero.of_pos q
  obtain ⟨f, m, k, j⟩ := exists_slots h.uniform n fun j => h.label.off (z j).2
  rw [← s] at j
  exact ⟨n, this, f, m, Z, k, z, (h.uniform.dist_eq_dist j (h.hasIntegral μ) ((r.avg q).lawSupportedIn₂ l) r.lawSupportedIn_barycentre).trans_le (i.trans d.le)⟩

end Averages
end SteinbergRankThree.Smooth
