import Gln.GaussianModel.SteinbergForms.Canonical.Twins.SectionsInLattice

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open Cover.Lengths (value)
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (toMap)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Fintype ι] [Fintype κ] {U : Set Site} {θ η s : ℝ} {M M' N : K.Mod ι}

theorem dep_zero (l : M ≤ N) : dep θ M N = 0 := dep_of_le (inf_le_of_left_le (le_sup_of_le_right l))

theorem dep_sup_le (l : M ≤ ball 0) (M' N) : dep θ (M ⊔ M') N ≤ dep θ M N + dep θ M' N := by
  rw [dep, sup_inf_assoc_of_le _ l, dep_eq l]; exact len_sup_le _ _ _

theorem dep_via (p : 0 ≤ θ) (i : M' ≤ ball 0) (M N) : dep θ M N ≤ dep θ M (M' ⊔ N) + dep θ M' N :=
  (dep_triangle p _ _ _).trans (add_le_add le_rfl (dep_le_of_le (by gcongr; simp) i))

theorem dep_act_le {f : K.Map ι κ} (h : f.act (ball 0) ≤ ball 0) (i : M ≤ ball 0) {N'} (l : f.act N ≤ N') : dep θ (f.act M) N' ≤ dep θ M N := by
  rw [dep_act h i]; exact dep_mono le_rfl (act_le_iff.1 (le_sup_of_le_right l))

theorem dep_self_inf (M N : K.Mod ι) : dep θ M (M ⊓ (ball θ ⊔ N)) = dep θ M N :=
  le_antisymm (by grw [dep_le_add _ _ N, dep_zero le_rfl, add_zero]) (dep_sup_ball (N := N) ▸ dep_mono le_rfl inf_le_right)

theorem dep_preact {f : K.Map ι κ} (h : f.act (ball 0) ≤ ball 0) (i : M ≤ ball 0) (N) : dep θ M (M ⊓ f.submodulePreimage (ball θ ⊔ N)) = dep θ (f.act M) N := by
  rw [dep_act h i, ← dep_self_inf M (f.submodulePreimage _), sup_eq_right.2 (act_le_iff.1 (le_sup_of_le_left (act_ball_le h θ)))]

theorem dep_pow_pow (M N : K.Mod Unit) : dep θ (M.pow ι) (N.pow ι) = Nat.card ι * dep θ M N := by
  rw [dep, dep, ← len_pow _ _, pow_sup, pow_inf, ball_pow, ball_pow]

theorem dep_le_rk (p : 0 ≤ θ) (i : M ≤ ball 0) (N) : dep θ M N ≤ θ * rk (span M) := by
  rw [dep_eq i]; exact len_le_mul_rk p (le_sup_of_le_left (by grw [i]; simp))

theorem dep_twist (s θ) (M N : K.Mod ι) (i : M ≤ ball 0) (p : 0 ≤ s) : dep (s + θ) (twist s M) (twist s N) = dep θ M N := by
  rw [dep_eq i, dep_eq ((twist_le _ p).trans i), ← len_twist s M _]; simp

theorem exists_summand (N : K.Mod ι) (p : 0 ≤ s) : ∃ X, twist s (lat X) ≤ ball θ ⊔ N ∧ s * exc ⊤ X ≤ dep θ (ball 0) N := by
  obtain ⟨X, l, e⟩ := exists_lift (Y := twist (-s) (ball θ ⊔ N)) le_rfl
  refine ⟨X, by simpa [-Hom.map_sup] using (twist s).mono l, ?_⟩
  have := mul_excess_lead_le (ball 0) (ball θ ⊔ N) p
  rw [lead, lead, ← e] at this; simpa [dep, excess_of_ge₂] using this

theorem act_diag_pow (f : K.Map Unit Unit) (M : K.Mod Unit) : (diag ι f).act (M.pow ι) = (f.act M).pow ι := by
  have e : diag ι f = (Lin.Map.ofMat (.pull (·, ()))).comp ((f.right ι).comp (.ofMat (.pull Prod.fst))) := by ext; simp [diag_apply]
  ext z; rw [e]; simp only [mem_act, mem_pow]
  refine ⟨fun ⟨x, h, e⟩ i => ⟨_, h i, by simp [← e]⟩, fun h => ?_⟩
  choose x h e using h
  exact ⟨(x · ()), h, funext fun i => by simpa using congrFun (e i) ()⟩

theorem diag_le_self {f : K.Map Unit Unit} (i : f.act (ball 0) ≤ ball 0) (o : Lies U M) (a : On Uᶜ f.graph := by sites) : (diag ι f).act M ≤ M := by
  have := Lies.act (lies_ball _ 0) a
  grw [show diag ι f = (Lin.Map.ofMat (.pull (·, ()))).comp (wide ι f) by ext; simp [diag_apply, wide], act_comp, act_wide a, i, product_ball, act_ofMat, map_le_iff]
  intro x; simp +contextual

theorem dep_row (p : 0 ≤ θ) (r : K.Map ι Unit) {W : K.Mod Unit} {Z : K.Sub Unit} (o : On U r.graph) (a : Lies U N := by sites) (b : Lies Uᶜ W := by sites)
    (c : On Uᶜ Z := by sites) : dep θ (ball 0) (W.pow ι ⊔ (N ⊔ (sub Z).pow ι)) ≤ dep θ (ball 0) (W ⊔ sub Z) + exc ⊤ Z * dep θ (r.submodulePreimage (ball θ)) N := by
  have i := lat_le_ball r.ker
  have x := dep_split (θ := θ) i i ((W ⊔ sub Z).pow ι)
  have e : dep θ (lat r.ker) ((W ⊔ sub Z).pow ι) = dep θ (ball 0) (W ⊔ sub Z) * rk r.ker := by
    rw [dep_eq i, dep_eq le_rfl, ← fibreRank_lat, ← len_smul_left _ _ _, ball_smul, twist_zero, smul_lat, inf_comm, len_inf_of_le (lat_le_sub _), pow_sup (ball θ), ball_pow]
  nth_rw 1 [← ball_pow, dep_pow_pow, e] at x
  have k := r.rk_ker_add_range; have l := rk_mono (le_top (a := r.range))
  simp only [rk_top, Nat.card_unique, Nat.cast_one] at l
  rw [dep_split i i, ← dep_sup_pow p c (by simpa using Lies.lies_submodulePreimage (lies_ball U θ) o)]
  refine add_le_add (le_trans (dep_mono le_rfl (N' := lat r.ker ⊔ (W ⊔ sub Z).pow ι) (by rw [pow_sup]; gcongr; simp)) ?_) (dep_mono ?_ le_sup_right)
  · nlinarith [dep_nonneg θ (ball 0) (W ⊔ sub Z)]
  · grw [lat_le_sub, ← preact_sub]; gcongr; simp

theorem gap_kernel {a r : K.Map ι κ} {c : K.Map ι ι} (p : 0 ≤ θ) (ia : a.act (ball 0) ≤ ball 0) (ir : r.act (ball 0) ≤ ball 0) (ic : c.act (ball 0) ≤ ball 0) :
    gap θ (c.act (ball 0 ⊓ a.submodulePreimage (ball θ))) (r.submodulePreimage (ball θ)) ≤ 2 * dep θ ((a - r.comp c).act (ball 0)) ⊥ + dep θ (ball 0) (c.act (ball 0)) := by
  have i : (a - r.comp c).act (ball 0) ≤ ball 0 := (act_sub_le ..).trans (sup_le ia (by grw [act_comp, ic, ir]))
  have k {f g : K.Map ι κ} (l : f.submodulePreimage (ball θ) ⊓ (a - r.comp c).submodulePreimage (ball θ) ≤ g.submodulePreimage (ball θ)) :
      dep θ (c.act (ball 0 ⊓ f.submodulePreimage (ball θ))) (c.act (ball 0 ⊓ g.submodulePreimage (ball θ))) ≤ dep θ ((a - r.comp c).act (ball 0)) ⊥ := by
    grw [dep_act_le ic inf_le_left le_rfl, dep_le_add _ _ ((a - r.comp c).submodulePreimage (ball θ)), sup_eq_right.2 (act_le_iff.1 (act_ball_le i θ)), inf_assoc, l,
      dep_zero le_rfl, dep_act i le_rfl, inf_le_left]; simp
  have x := k (f := a) (g := r.comp c) fun x ⟨u, v⟩ => (mem_preact _).2 (by simpa using sub_mem ((mem_preact _).1 u) ((mem_preact _).1 v))
  have y := k (f := r.comp c) (g := a) fun x ⟨u, v⟩ => (mem_preact _).2 (by simpa using add_mem ((mem_preact _).1 u) ((mem_preact _).1 v))
  rw [show (r.comp c).submodulePreimage (ball θ) = c.submodulePreimage (r.submodulePreimage (ball θ)) by ext; simp [mem_preact], act_inf_preact c (ball 0) (r.submodulePreimage _)] at x y
  have z : dep θ (r.submodulePreimage (ball θ)) (c.act (ball 0) ⊓ r.submodulePreimage (ball θ)) ≤ dep θ (ball 0) (c.act (ball 0)) := by
    grw [← dep_sup_ball, ← sup_inf_assoc_of_le _ (act_le_iff.1 (act_ball_le ir θ)), inf_comm, dep_self_inf, le_top (a := r.submodulePreimage _), dep_top]
  grw [inf_le_right (a := c.act _)] at x
  unfold gap; linarith [dep_triangle p (r.submodulePreimage (ball θ)) (c.act (ball 0) ⊓ r.submodulePreimage (ball θ)) (c.act (ball 0 ⊓ a.submodulePreimage (ball θ)))]

theorem dep_fraction {a : K.Map ι Unit} {c : K.Map ι ι} {A} (p : 0 ≤ θ) (ia : a.act (ball 0) ≤ ball 0) (ic : c.act (ball 0) ≤ ball 0) (oa : On U a.graph)
    (oc : On U c.graph) (o : On Uᶜ A) :
    dep θ (a.submodulePreimage (ball θ ⊔ sub A)) (c.submodulePreimage (ball θ ⊔ (c.act (ball 0 ⊓ a.submodulePreimage (ball θ)) ⊔ sub (A.pow ι)))) = 0 := by
  have k {κ} [Finite κ] {f : K.Map ι κ} (h : On U f.graph) : f.act ((sub A).pow ι) ≤ sub (A.pow κ) := by simpa using act_pow_le f A
  have := Lies.lies_submodulePreimage (lies_ball U θ) oa; have := Lies.act (lies_ball U 0) oa
  have x := dep_inf (θ := θ) ⊤ (a.submodulePreimage (ball θ ⊔ sub A)) (ball 0 ⊓ a.submodulePreimage (ball θ ⊔ ⊥) ⊔ (sub A).pow ι)
  have y := dep_sup_pow (M := a.act (ball 0)) (N := ⊥) p o
  rw [inf_eq_right.2 (sup_le_sup_left (sup_le (inf_le_of_right_le (by gcongr; simp)) (act_le_iff.1 ((k oa).trans (by simp)))) _), dep_sup_ball,
    dep_sup_pow p o (by simp) (by rw [sup_bot_eq]; sites), dep_top, dep_top, dep_preact ia le_rfl, ← dep_act ia le_rfl, ← y, top_inf_eq, dep_ball_sup p] at x
  simp only [bot_sup_eq, sup_bot_eq, pow_unit, left_eq_add] at x
  refine le_antisymm ((dep_mono le_rfl (act_le_iff.1 ?_)).trans x.le) (dep_nonneg ..)
  rw [act_sup]; exact le_sup_of_le_right (sup_le_sup_left (k oc) _)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {α : Type} [Fintype α] {σ : Scales} {t v w z : Width}

theorem _root_.SteinbergForms.Canonical.Valued.act_le {β} [Fintype β] {f φ} (h : Valued Y f (φ : K.Map α β)) : φ.act (ball 0) ≤ ball 0 := by
  simpa [← act_twist] using (twist (-1)).mono (act_le_iff.2 ((Sees.ball.sees_preact h).len_eq one_pos 0).1)

theorem _root_.SteinbergForms.Canonical.Valued.left_le {β} [Fintype β] {f φ} (h : Valued Y f (φ : K.Map α β)) (m) : (φ.left (Fin m)).act (ball 0) ≤ ball 0 := by
  grw [← ball_left, ValuedField.act_left, h.act_le, ball_left]

variable (Y) in
def Scales.jets (σ : Scales) (v : Width) (E) := (Y.gauss.jet (σ.div v) E).act (lat (Y.frame (σ.div v)))

theorem jets_le (v E) : σ.jets Y v E ≤ lat (Y.gauss.jets E) := (act_mono _ (lat_le_ball _)).trans (σ.jet_le ..)
theorem jets_le_ball (v E) : (σ.jets Y v E).right ι ≤ ball 0 := by grw [jets_le, lat_le_ball, ball_right]
theorem lies_jets (v E) : Lies Y.sites (σ.jets Y v E) := Lies.act (lies_lat.2 (Y.on_frame _)) (Y.gauss.on_jet ..)

theorem dep_jets_le (p : 0 ≤ θ) (v E N) : dep θ ((σ.jets Y v E).right Unit) N ≤ θ * rk (Y.frame (σ.div v)) := by
  grw [dep_le_rk p (jets_le_ball v E)]; gcongr; simpa [Scales.jets] using Lin.Map.rk_image_le ..

structure Kernel (σ : Scales) (U : Set Site) (θ η : ℝ) (z w : Width) (r : Y.Pt → K.Map α Unit) (H : Y.Pt → K.Mod α) (N : K.Mod α) : Prop where
  countable : U.Countable
  off : Disjoint Y.sites U
  weighs : Weighs Y H N
  lies (y) : Lies U (H y)
  lies' : Lies (Y.sites ∪ U) N
  on (y) : On U (r y).graph
  integral : ∀ᶠ y in Y.gauss.mean.ae, (r y).act (ball 0) ≤ ball 0
  near : (Y.gauss.mean fun y => gap θ (H y) ((r y).submodulePreimage (ball θ))) ≤ η
  few (E) : ∃ P ≤ (σ.jets Y z E).right α, Lies (Y.sites ∪ U) P ∧ dep θ ((σ.jets Y z E).right α) P ≤ η ∧ ∀ {V A}, Fam Y V A → Disjoint U V →
    dep θ P ((N ⊔ (sub (value Y A)).pow α).left _) ≤ dep θ ((σ.jets Y (z + w) E).right Unit) ((sub (value Y A)).left _)

theorem Kernel.mono {r H V} {N : K.Mod α} (h : Kernel (Y := Y) σ U θ η z w r H N) (l : U ⊆ V) (c : V.Countable) (d : Disjoint Y.sites V) : Kernel σ V θ η z w r H N :=
  have k := Set.union_subset_union_right Y.sites l
  ⟨c, d, h.weighs, fun y => Lies.mono (h.lies y) l, Lies.mono h.lies' k, fun y => On.mono (h.on y) l, h.integral, h.near,
    fun E => (h.few E).imp fun _ ⟨a, b, c, e⟩ => ⟨a, Lies.mono b k, c, fun f d => e f (d.mono_left l)⟩⟩

theorem Kernel.le {r H e} {N : K.Mod α} (h : Kernel (Y := Y) σ U θ η z w r H N) (l : η ≤ e) : Kernel σ U θ e z w r H N :=
  { h with near := h.near.trans l, few := fun E => (h.few E).imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c.trans l, d⟩ }

theorem kernel {a : Matrix Unit α _} {c : Matrix α α _} {r : Y.Pt → K.Map α Unit} (fa : ∀ k i, (σ.chart Y).IsForm (t + w) (a k i))
    (fc : ∀ k i, (σ.chart Y).IsForm t (c k i)) (u : U.Countable) (d : Disjoint Y.sites U) (oa : ∀ k i y, (a k i y).On U) (oc : ∀ k i y, (c k i y).On U)
    (o : ∀ y, On U (r y).graph) (i : ∀ y, (r y).act (ball 0) ≤ ball 0) (p : 0 < θ)
    (near : 2 * (Y.gauss.mean fun y => dep θ ((toMap (a.map (· y)) - (r y).comp (toMap (c.map (· y)))).act (ball 0)) ⊥) +
      (Y.gauss.mean fun y => dep θ (ball 0) ((toMap (c.map (· y))).act (ball 0))) ≤ η)
    (narrow : θ * Nat.card α * (rk (Y.frame (σ.div z)) - rk (Y.frame (σ.div (z - t)))) +
      rk (Y.frame (σ.div (z - t))) * (Y.gauss.mean fun y => dep θ (ball 0) ((toMap (c.map (· y))).act (ball 0))) ≤ η) :
    Kernel σ U θ η z w r (fun y => (toMap (c.map (· y))).act (ball 0 ⊓ (toMap (a.map (· y))).submodulePreimage (ball θ)))
      ((toMap (c.map Y.gauss.value)).act (ball 0 ⊓ (toMap (a.map Y.gauss.value)).submodulePreimage (ball θ))) := by
  have va := valued fa; have vc := valued fc
  have k := (Weighs.ball 0).inf ((Weighs.ball θ).weighs_preact va.graph)
  refine ⟨u, d, k.act vc.graph, fun y => Lies.act (Class.inf _ (by simp) (Lies.lies_submodulePreimage (by simp) (FilledFibreForms.on_toMap (oa · · y)))) (FilledFibreForms.on_toMap (oc · · y)),
    Lies.act (Class.inf _ (by simp) (Lies.lies_submodulePreimage (by simp) (FilledFibreForms.on_toMap fun k i => on_val (fa k i) (oa k i)))) (FilledFibreForms.on_toMap fun k i => on_val (fc k i) (oc k i)), o, .of_forall i,
    (Y.gauss.mean.mono_ae ((va.1.and vc.1).mono fun y h => gap_kernel p.le h.1 (i y) h.2)).trans (by rwa [Weight.map_add, Weight.const_mul]), fun E => ?_⟩
  have e := sub_add_cancel z t
  have ic := matrix_le fc e; have jc := jet_matrix fc e; have oC := on_matrix fc e oc
  generalize Lin.Map.matrix (fun k i => Y.act _ _ (c k i)) = C at ic jc oC
  have j v E : ((Y.gauss.jet (σ.div v) E).right α).act (ball 0) ≤ (lat (Y.gauss.jets E)).right α := by grw [← ball_right, act_right, σ.jet_le]
  have b v E : ((Y.gauss.jet (σ.div v) E).right α).act (ball 0) ≤ ball 0 := by grw [j, lat_le_ball, ball_right]
  have iC : C.act (ball 0) ≤ ball 0 := by grw [ic, lat_le_ball, ball_right]
  refine ⟨((Y.gauss.jet _ E).right α).act (C.act (ball 0)), by grw [ic, act_right]; rfl,
    Lies.act (Lies.act (by simp) oC) (.right (On.inl (Y.gauss.on_jet ..))), ?_, fun {V A} f d => ?_⟩
  · have x := dep_split (θ := θ) ic iC ⊥
    have y := dep_act_le (θ := θ) (N := ⊥) (N' := ⊥) (b z (σ.div (z - t))) iC (by simp)
    have onto : σ.jets Y (z - t) (σ.div (z - t)) = lat (Y.gauss.jets _) := by
      simpa [Y.gauss_lattice, Scales.jets, show Y.gauss.height (σ.div (z - t)) = 0 from height_std ..] using Y.gauss.onto (D := σ.div (z - t)) le_rfl
    have m := ((Weighs.ball θ).weighs_preact vc.graph).colength p (σ.div (z - t))
    grw [jc, dep_act (vc.left_le _) (b ..), sup_bot_eq, ← ball_left θ, preact_left, ← ball_right 0 (κ := α), act_right] at y
    replace y := (dep_mono (M := (sub (Y.gauss.jets (σ.div (z - t)))).right α ⊓ ball 0) ?_ le_rfl).trans y
    rw [dep_inf_ball, m, Y.gauss.mean.congr_ae (g := fun y => θ * Nat.card α - dep θ (ball 0) ((toMap (c.map (· y))).act (ball 0))) (vc.1.mono fun y i => ?_),
      Weight.map_sub, mean_const, ball_right] at y
    nth_rw 1 [← lat_right, dep_eq (lat_le_ball _), sup_bot_eq, len_lat_ball _ p.le, rk_right, sup_bot_eq] at x
    grw [Scales.jets, ← act_right, dep_act_le (b ..) (by grw [lat_le_ball, ball_right]) le_rfl]; linarith
    · have := dep_split (θ := θ) i i (sub ⊥)
      rw [dep_ball p.le, dep_act i le_rfl] at this; simp [-Nat.card_eq_fintype_card] at this ⊢; linarith
    · rw [← ball_right, ← right_inf, ← lat, ← onto, Scales.jets]; gcongr; simp
  have := f.on
  have x := ((((Weighs.ball θ).sup f.reads.weighs).weighs_preact va.graph).dep_jets (((Weighs.ball θ).sup ((k.act vc.graph).sup f.reads.pow.weighs)).weighs_preact vc.graph) p E).trans
    (mul_eq_zero_of_right _ ((Y.gauss.mean.congr_ae ((va.1.and vc.1).mono fun y i => ?_)).trans (mean_const _ 0)))
  · have e : z - t + (t + w) = z + w := by abel
    grw [jc, dep_act (vc.left_le _) (b ..), dep_le_add _ _ (((toMap (a.map Y.gauss.value)).left _).submodulePreimage (ball θ ⊔ (sub (value Y A)).left _)),
      ← dep_act (va.left_le _) (b ..), ← jet_matrix fa e, matrix_le fa e, act_right, j, lat_le_sub (Y.gauss.jets E)]
    simp only [left_sup, ← preact_left, ball_left, Lax.map_pow] at x ⊢
    rw [x, add_zero]; rfl
  have oA : On U (toMap (a.map (· y))).graph := FilledFibreForms.on_toMap (oa · · y)
  have oC : On U (toMap (c.map (· y))).graph := FilledFibreForms.on_toMap (oc · · y)
  dsimp only at i ⊢
  generalize toMap (a.map (· y)) = a, toMap (c.map (· y)) = c at oA oC i ⊢
  exact dep_fraction p.le i.1 i.2 oA oC (On.compl (f.on y) d)

end SteinbergForms.Canonical.PairedFactors
