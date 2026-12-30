import Gln.GaussianModel.QuaternionForms.Cover.Refinement.KernelLattice

noncomputable section
namespace QuaternionForms.Refine
open GaussianFoundations.Laurent Set Function MulOpposite MeasureTheory Filter Topology
open PowerSeries (X C)
open scoped ENNReal PowerSeries
set_option linter.unusedSectionVars false

variable {F D ι : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] (S : Scaling F D)
  {T : SeriesSpace F} {K : RIdeal (𝒪 F)⟦X⟧} {g : 𝔖} {V : Set (Pt (Pair F))}

def cfg (s : ι → D) : Pt (ConfigurationRing F ι) := (ConfigurationRing.lift fun i => S.move (s i) (.id F)).pt

def graph (σ : D) : Pt (Pair F) := ((S.move σ (.id F)).pair (.id F)).pt

theorem graph_eq : graph S = fun σ => cfg S ![σ, 1] :=
  funext fun σ => congrArg (fun x => (ConfigurationRing.lift x).pt) (funext (by simp))

@[fun_prop] theorem continuous_cfg : Continuous (cfg S : (ι → D) → _) := by
  simpa [comp_def, ← cfg.eq_1] using (S.continuousOn_move fun _ : ι => .id F).comp_continuous (f := fun s => (s, (NHom.id (𝒪 F)).pt)) (by fun_prop)
    (by simp [Point.depth])

theorem cfg_inj {s t : ι → D} (h : cfg S s = cfg S t) (j) (e : s j = t j) (i) : s i = t i := by
  refine S.move_injective (x := .id F) (by simp [Point.depth]) (Point.ext fun a => ?_)
  have : (cfg S s).hom (ConfigurationRing.var F j (S.int (s i / s j) a)) = (cfg S s).hom (ConfigurationRing.var F i a) := (Pt.hom_pt_inj _).2 (by simp [← S.int_mul])
  rw [h] at this
  simpa [← S.int_mul, e] using (Pt.hom_pt_inj _).1 this

@[fun_prop] theorem continuous_graph : Continuous (graph S) := by rw [graph_eq]; fun_prop

theorem embedding_graph : MeasurableEmbedding (graph S) :=
  (continuous_graph S).measurableEmbedding (graph_eq S ▸ fun _ _ h => cfg_inj S h 1 rfl 0)

theorem cfg_above {s : ι → D} {j} (e : s j = 1) : cfg S s ∈ Pt.above (ConfigurationRing.var F j).hom := Pt.mem_above.2 fun _ _ => (Pt.rks_pt _).trans (by simp [e])

theorem regular_image {X R : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [NRing R] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → Pt R} (c : Continuous f) : (μ.map f).Regular :=
  have := Measure.InnerRegular.map_of_continuous (μ := μ) c
  inferInstance

theorem meas_of_measure (h : T.IsKernel K) {P : Profile D} (e : T.measure K = P.measure.map (graph S)) : meas T.pair (sub K) = P.measure.map (graph S) :=
  have := regular_image P.measure (continuous_graph S)
  (lat h).meas_eq (ConfigurationRing.var F 1).hom T.frames (fun _ p => T.pair_snd (p.symm.apply 0).symm)
    ((embedding_graph S).ae_map_iff.2 (.of_forall (graph_eq S ▸ fun _ => cfg_above S rfl))) fun _ p => e ▸ h.len_eq p

theorem symm_copy (e : g • T.frame = T.frame) : Symm T.pair (MulSemiringAction.toRingEquiv 𝔖 _ g) id := by
  refine ⟨measurable_id, (g • ·), smul_one _, fun w => (exists_frame (T.frames 0, g⁻¹ • (w, T.frames 0))).imp fun z l a p => ?_,
    fun ρ => ⟨g⁻¹ • ρ, fun a => by simp [Act.smul_apply], by simp⟩⟩
  have k {R : Type} [NRing R] {a : R} (p : a ⫫ z) : a ⫫ T.frames 0 ∧ g • a ⫫ w ∧ g • a ⫫ T.frames 0 :=
    (apart_prod.1 (l.of_frame p)).imp_right fun h => by simpa using h.smul g
  refine ⟨(k p).2.1, show g • T.pair a = T.pair (g • a) from configuration_apart_induction p (Fin.forall_fin_two.2 ⟨fun a p => ?_, fun a p => ?_⟩)
    (by simp +contextual) (by simp +contextual)⟩
  · rw [← map_smul (ConfigurationRing.var F _).hom, T.pair_fst (k p).1, T.pair_fst (k p).2.2, smul_actOver e]
  · rw [← map_smul (ConfigurationRing.var F _).hom, T.pair_snd (k p).1, T.pair_snd (k p).2.2, Series.copy_C₁]

def intEquiv (τ : D) : 𝒪 F ≃+* 𝒪 F :=
  { (S.int τ).toRingHom with invFun := S.int τ⁻¹, left_inv := fun _ => 𝒪.ext (S.inv_apply_apply ..), right_inv := fun _ => 𝒪.ext (S.apply_inv_apply ..) }

@[simp] theorem int_comp_const (τ : D) : (S.int τ).comp (𝒪.ofConst F) = 𝒪.ofConst F := NHom.ext (S.int_const τ)

theorem symm_shift (T : SeriesSpace F) (τ : D) : ∃ t, Symm T.pair (intEquiv S τ) t ∧ ∀ σ, t (graph S σ) = graph S (σ * τ⁻¹) := by
  let α := (ConfigurationRing.var F 0).pair (S.move τ (ConfigurationRing.var F (1 : Fin 2)))
  have m := (Pt.continuous_scale (R := Pair F) (expPosition_pos τ⁻¹)).measurable
  refine ⟨_, ⟨m.comp (Pt.measurable_comap α), α, map_one _, fun w => (exists_frame (w, T.frames 0)).imp fun z l a p => ?_,
    fun ρ => ⟨(S.int τ⁻¹).toAct.comp (ρ.comp α.toAct), fun _ => rfl, ?_⟩⟩, fun σ => ?_⟩
  · have p := apart_prod.1 (l.of_frame p)
    refine ⟨α.apart p.1, show (S.int τ).series (T.pair a) = T.pair (α a) from configuration_apart_induction p.2 (Fin.forall_fin_two.2 ⟨fun a p => ?_, fun a p => ?_⟩)
      (by simp +contextual) (by simp +contextual)⟩
    · simp [α, T.pair_fst p, T.actOver_apply]
    · simp [α, T.pair_snd p, T.pair_snd (NHom.apart _ p)]
  · rw [Act.measure_rescale (expPosition_pos τ⁻¹) fun _ _ => S.rks_apply _, Act.measure_comp_toAct, Measure.map_map m (by fun_prop)]
  · have e : (S.move (σ * τ⁻¹) (.id F)).pair (.id F) = (S.int τ⁻¹).comp (((S.move σ (.id F)).pair (.id F)).comp α) :=
      ConfigurationRing.hom_ext (by simp [α]) (by simp [α, ← S.int_mul])
    ext s a
    rw [comp_apply, Pt.lenTo_scale (expPosition_pos _), graph, graph, e]
    exact ((S.int τ⁻¹).lenTo_depth S.depth_int (expPosition_pos _) _ _).symm

theorem Lat.mul_mem {J : Sub Unit F} (h : Lat T.pair J) (c : Colattice K) (l : sub K ≤ J) (x : ∀ f ∈ J, X * f ∈ J) {f : (𝒪 F)⟦X⟧} (k : f ∈ J) (g) :
    f * g ∈ J := by
  have d (n : ℕ) : ∃ q, f * g - X ^ n * q ∈ J := by
    induction n generalizing g with
    | zero => exact ⟨f * g, by simp⟩
    | succ n i =>
      obtain ⟨g, c, rfl⟩ : ∃ g' c, g = X * g' + C c := ⟨_, _, g.eq_X_mul_shift_add_const⟩
      refine (i g).imp fun q m => ?_
      convert J.add_mem (x _ m) (J.smul_mem (op c) k) using 1
      rw [smul_eq, mul_add, (PowerSeries.commute_X f).left_comm, pow_succ', mul_assoc, mul_sub, add_sub_right_comm]; rfl
  obtain ⟨⟨m⟩⟩ := h
  obtain ⟨N, p, b, B⟩ := c
  choose q d using d
  refine (m.ker _).1 (funext fun i => 𝒪.ext (eq_zero_of_rks fun s => le_antisymm ?_ (rks_nonneg ..)))
  have t (k) : Tendsto (fun n => rks s (B.rem (X ^ n * q n) k : F)) atTop (𝓝 0) :=
    tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le (rks_nonneg ..), fun _ h => (B.eventually_rem s h).mono fun _ h => h _ _⟩
  refine (ge_of_tendsto' (tendsto_finsetSum .univ fun k _ => t k) fun n => ?_).trans (by simp)
  have e := (m.ker _).2 (J.add_mem (d n) (l (B.sub_rem (X ^ n * q n))))
  have c (f : (𝒪 F)⟦X⟧) (c) : f * C c = op c • f := (smul_eq (op c) f).symm
  simp only [sub_add_sub_cancel, map_sub, sub_eq_zero, c, map_sum, map_smul] at e
  rw [e, Finset.sum_apply]
  exact (Finset.le_sum_of_subadditive (fun a : 𝒪 F => rks s (a : F)) (by simp) (fun _ _ => rks_add_le ..) _ _).trans
    (Finset.sum_le_sum fun k _ => by simpa using rks_mul_le_of_left (r := 0) (𝒪.v_nonneg (m.j (b k) i)) s _)

theorem exists_part (h : T.IsKernel K) (v : MeasurableSet V) : ∃ L, sub L = part T.pair V (sub K) ∧
    (∀ g : 𝔖, g • T.frame = T.frame → ∀ f ∈ L, g • f ∈ L) ∧ ∀ a, a ⫫ T.frame → T.actOver (𝒪.ofConst F) a ∈ RIdeal.stab L := by
  have l := lat h
  refine ⟨.mk' (part T.pair V (sub K)) (zero_mem _) (fun _ h _ => add_mem h) fun f => (l.part v).mul_mem h.lattice le_part
    fun f => l.mul_mem_part (fun f m => ?_) () (fun _ _ => PowerSeries.commute_X _) v, rfl, fun g e f => (symm_copy e).mem_part l l (fun f m => ?_) v v (mapsTo_id _),
    fun a p f => l.mul_mem_part (h.stable p) (a, T.frames 0, T.actOver (𝒪.ofConst F)) (fun b q => ?_) v⟩
  · exact (PowerSeries.commute_X f).eq ▸ RIdeal.mul_mem (I := K) m _
  · exact fixed h.lies e ▸ (RIdeal.smul_mem_copy (I := K) (g := g)).2 m
  · refine configuration_apart_induction q (Fin.forall_fin_two.2 ⟨fun b q => ?_, fun b q => ?_⟩) (by simp +contextual) (by simp +contextual)
    · rw [T.pair_fst (by apart!)]; exact (apart_prod.1 q).1.comm.map _
    · rw [T.pair_snd (by apart!)]; exact (Series.C_apart₁ (by apart!)).comm

theorem isKernel_iInf {α : Type*} {L : α → RIdeal (𝒪 F)⟦X⟧} (h : T.IsKernel K) (l : ∀ i, K ≤ L i) (s : ∀ i, Saturated (sub (L i)))
    (c : ∀ i (g : 𝔖), g • T.frame = T.frame → ∀ f ∈ L i, g • f ∈ L i) (t : ∀ i a, a ⫫ T.frame → T.actOver (𝒪.ofConst F) a ∈ RIdeal.stab (L i)) :
    T.IsKernel (⨅ i, L i) := by
  obtain ⟨⟨m⟩⟩ := lat h
  let J := ⨅ i, sub (L i)
  have := Module.Finite.of_surjective (J.mkQ ∘ₗ m.lift) (J.mkQ_surjective.forall.2 fun f =>
    ⟨m.j f, (Submodule.Quotient.eq _).2 ((Submodule.mem_iInf _).2 fun i => l i (m.lift_j f))⟩)
  have := Saturated.isLat (Y := J) (.iInf s)
  refine T.isKernel_of_surjective (T.frame.lies.of fun g e => ?_) (fun a p f => ?_) J.mkQ.toAddMonoidHom
    (fun f a => (congrArg J.mkQ (smul_eq (op a) f).symm).trans (map_smul ..)) J.mkQ_surjective (by simp [J])
  · ext f; simp only [RIdeal.mem_copy, Submodule.mem_iInf]
    exact forall_congr' fun i => ⟨fun k => by simpa using c i g e _ k, c i _ (inv_smul_eq_iff.2 e.symm) f⟩
  · simp only [Submodule.mem_iInf]; exact forall_imp fun i => t i a p f

end QuaternionForms.Refine
