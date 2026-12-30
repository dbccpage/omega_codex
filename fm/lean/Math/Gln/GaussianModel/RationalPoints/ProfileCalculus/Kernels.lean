import Gln.GaussianModel.RationalPoints.ProfileCalculus.Sections

noncomputable section
namespace GaussianFoundations.Points.Axis
open Lin.Sub Rules Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} (F : Axis c)
  {A : L.Sub ι} {J : L.Sub Unit} {S : Set Site} {φ ψ : Z → ℝ} {d w : ℝ} {y : c.Point}

theorem alg_K (φ) : c.Alg (F.K φ) := extended_mem (c.closed_alg _) (fun φ _ => F.factor.alg_K φ) φ
theorem on_K (l : F.sites ⊆ S) : On S (F.K φ) := extended_mem (On.closed S _) (fun _ _ => F.factor.on_K' l) φ
theorem const_value (y φ) : c.C (F.value y φ) :=
  extended_mem (c.closed_const _) (fun _ _ => c.const_perm.2 (Class.pack _ F.frame.const (c.σ.vanLaws.const ..))) φ
theorem on_value (l : F.sites ⊆ S) : On S (F.value y φ) :=
  extended_mem (On.closed S _) (fun _ _ => On.mono (On.image (F.frame.on_pack (c.σ.vanLaws.on ..)) F.g) l) φ

variable {F} in
theorem off (a : c.Alg A) (o : On F.sitesᶜ A) : F.Off A := ⟨a, o⟩
variable {F} in
theorem alg_of_off (h : F.Off A) : c.Alg A := h.1
variable {F} in
theorem on_of_off (h : F.Off A) : On F.sitesᶜ A := h.2

macro "axis_const" : tactic => `(tactic| first | exact Axis.const_T _ _ | exact Axis.const_Γ _ _ | exact Axis.const_value _ _ _ | assumption)

macro_rules | `(tactic| in_class_step) => `(tactic| first
  | axis_const | exact Axis.alg_K _ _ | apply Axis.on_T | apply Axis.on_K | apply Axis.on_value | apply Axis.on_Γ
  | exact Set.Subset.refl _ | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption)
  | (apply Axis.alg_of_off; assumption) | (apply Axis.on_of_off; assumption)
  | (apply Curve.alg_of_const; axis_const) | (apply Curve.finiteHeight_of_const; axis_const) | (apply Constants.neutral; axis_const)
  | ((show Axis.Off _ _); first | solve_by_elim (maxDepth := 2) | apply Axis.off))

theorem extends_K : Extends F.factor.K F.width := ⟨F.width_pos, F.factor.dist_K_le⟩
theorem K_eq (p : IsProfile φ) : F.K φ = F.factor.K φ := F.extends_K.eq p
theorem dist_K_le (p : Profile φ) (q : Profile ψ) : F.width * dist (F.K φ) (F.K ψ) ≤ Z.dist₁ φ ψ := F.extends_K.dist_le p q

theorem tendsto_K {β : Type*} {l : Filter β} {φ : β → Z → ℝ} (p : ∀ i, Profile (φ i)) (q : Profile ψ)
    (t : Tendsto (fun i => Z.dist₁ (φ i) ψ) l (𝓝 0)) : Tendsto (fun i => F.K (φ i)) l (𝓝 (F.K ψ)) := F.extends_K.tendsto_of p q t

theorem tendsto_cut (p : Profile ψ) : Tendsto (fun n => F.K (cut n ψ)) atTop (𝓝 (F.K ψ)) := F.tendsto_K (fun n => (p.cut n).profile) p p.tendsto_dist₁

@[simp] theorem K_zero : F.K 0 = ⊤ := (F.K_eq .zero).trans F.factor.K_zero
theorem K_sup (p : Profile φ) (q : Profile ψ) : F.K (φ ⊔ ψ) = F.K φ ⊓ F.K ψ :=
  have e := F.extends_K
  tendsto_nhds_unique (e.tendsto (p.sup q)) (((e.tendsto p).inf_nhds (e.tendsto q)).congr fun n => by rw [cut_sup, F.factor.K_sup (p.cut n) (q.cut n)])

theorem K_anti (p : Profile φ) (q : Profile ψ) (l : φ ≤ ψ) : F.K ψ ≤ F.K φ := by rw [← sup_eq_right.2 l, F.K_sup p q]; exact inf_le_left
theorem tr_K (p : Profile φ) (u : Z) : c.tr u (F.K φ) = F.K (Z.shift u φ) :=
  tendsto_nhds_unique (((c.tr u).tendsto_iff (.of_forall fun _ => F.alg_K _) (F.alg_K φ)).2 (F.tendsto_cut p))
    ((F.tendsto_K (fun n => (p.cut n).profile.shift u) (p.shift u) (by simpa using p.tendsto_dist₁)).congr fun n => by
      rw [F.K_eq (p.cut n), F.K_eq ((p.cut n).shift u)]; exact (F.factor.tr_K (p.cut n) u).symm)

theorem copy_K (p : Profile φ) (g) : (F.copy g).K φ = perm g (F.K φ) :=
  tendsto_nhds_unique ((F.copy g).extends_K.tendsto p) ((((perm g).continuous.tendsto _).comp (F.extends_K.tendsto p)).congr fun _ => (perm_mul ..).symm)

theorem van_graph (f : y.Fine) (p : IsProfile φ) : F.factor.van (c.square.graph ⟨y, f⟩ φ) = perm F.g (F.frame.van (y.graph φ)) :=
  congrArg (fun J => perm F.g (F.frame.van J)) (c.square_graph ⟨y, f⟩ p)

theorem van_graph_sup (f : y.Fine) (p : IsProfile φ) (q : IsProfile ψ) :
    F.frame.van (y.graph (φ ⊔ ψ)) = F.frame.van (y.graph φ) ⊓ F.frame.van (y.graph ψ) := by
  simp only [Frame.van, y.graph_sup, c.σ.vanLaws.sup (f.regular p) (f.regular q), F.frame.packing.packs.pack_inf]

theorem extends_value (f : y.Fine) : Extends (fun φ => perm F.g (F.frame.van (y.graph φ))) F.width := by
  refine ⟨F.width_pos, fun {φ ψ} p q => ?_⟩
  have r {φ} (p : IsProfile φ) : F.width * rk (F.frame.van (y.graph φ)) = max (F.width - mass φ) 0 := by
    have h := F.factor.rk_van (c.square.graph ⟨y, f⟩ φ)
    rwa [F.van_graph f p, c.square.degree_graph ⟨y, f⟩ p, Emb.rk_eq] at h
  have e : Z.dist₁ φ ψ = mass (φ ⊔ ψ) - mass (φ ⊓ ψ) := dist₁_eq p.2 q.2
  simp only [Emb.dist_eq]; simp only [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, ← F.van_graph_sup f, p, q, mul_add, mul_sub, sup_comm ψ, r, p.sup q]
  have := mass_sup_add_inf p q; have := mass_mono p (p.sup q) le_sup_left; have := mass_mono q (p.sup q) le_sup_right
  simp only [max_def]; split_ifs <;> linarith

theorem value_eq (f : y.Fine) (p : IsProfile φ) : F.value y φ = F.factor.van (c.square.graph ⟨y, f⟩ φ) :=
  ((F.extends_value f).eq p).trans (F.van_graph f p).symm

theorem dist_value_le (f : y.Fine) (p : Profile φ) (q : Profile ψ) : F.width * dist (F.value y φ) (F.value y ψ) ≤ Z.dist₁ φ ψ :=
  (F.extends_value f).dist_le p q

theorem tendsto_value {β : Type*} {l : Filter β} {φ : β → Z → ℝ} (f : y.Fine) (p : ∀ i, Profile (φ i)) (q : Profile ψ)
    (t : Tendsto (fun i => Z.dist₁ (φ i) ψ) l (𝓝 0)) : Tendsto (fun i => F.value y (φ i)) l (𝓝 (F.value y ψ)) := (F.extends_value f).tendsto_of p q t

theorem tendsto_value_cut (f : y.Fine) (p : Profile ψ) : Tendsto (fun n => F.value y (cut n ψ)) atTop (𝓝 (F.value y ψ)) :=
  F.tendsto_value f (fun n => (p.cut n).profile) p p.tendsto_dist₁

theorem eventually_value : ∀ᶠ y in c.generic, ∀ φ, Profile φ → y.Dom (F.K φ) ∧ y (F.K φ) = F.value y φ := by
  filter_upwards [eventually_comap.1 F.factor.val_K, Curve.fine] with y h f φ p
  replace h n := h ⟨y, f⟩ rfl _ (p.cut n)
  have t := F.extends_K.tendsto p
  have d : y.Dom (F.K φ) := (y.closed _).mem_of_tendsto t (.of_forall fun n => (h n).1)
  exact ⟨d, tendsto_nhds_unique ((y.emb.tendsto_iff (.of_forall fun n => (h n).1) d).2 t)
    ((F.tendsto_value_cut f p).congr fun n => (F.value_eq f (p.cut n)).trans (h n).2.symm)⟩

theorem value_zero (f : y.Fine) : F.value y 0 = ⊤ := by
  rw [F.value_eq f .zero]; refine F.factor.eq_of_le le_top ?_
  rw [F.factor.rk_van, c.square.degree_graph ⟨y, f⟩ .zero]; simp

theorem value_sup (f : y.Fine) (p : Profile φ) (q : Profile ψ) : F.value y (φ ⊔ ψ) = F.value y φ ⊓ F.value y ψ :=
  have e := F.extends_value f
  tendsto_nhds_unique (e.tendsto (p.sup q)) (((e.tendsto p).inf_nhds (e.tendsto q)).congr fun n => by
    rw [cut_sup, F.van_graph_sup f (p.cut n) (q.cut n), Hom.map_inf])

theorem copy_value (f : y.Fine) (p : Profile φ) (g) : (F.copy g).value y φ = perm g (F.value y φ) :=
  tendsto_nhds_unique (((F.copy g).extends_value f).tendsto p)
    ((((perm g).continuous.tendsto _).comp ((F.extends_value f).tendsto p)).congr fun _ => (perm_mul ..).symm)

theorem ideal_van (D) : F.Ideal (F.factor.van D) (c.square.degree D) := subset_closure ⟨D, rfl⟩
theorem ideal_top : F.Ideal ⊤ 0 := by simpa using F.ideal_van 0
theorem ideal_value (f : y.Fine) (p : Profile φ) : F.Ideal (F.value y φ) (mass φ) :=
  mem_closure_of_tendsto ((F.tendsto_value_cut f p).prodMk_nhds p.tendsto_mass)
    (.of_forall fun n => ⟨_, Prod.ext (F.value_eq f (p.cut n)).symm (c.square.degree_graph ⟨y, f⟩ (p.cut n))⟩)

section
variable {F}

theorem Ideal.induction {P : L.Sub Unit → ℝ → Prop} (h : F.Ideal J d) (closed : IsClosed {x : L.Sub Unit × ℝ | P x.1 x.2})
    (van : ∀ D, P (F.factor.van D) (c.square.degree D)) : P J d := closure_minimal (Set.range_subset_iff.2 van) closed h

theorem Ideal.const (h : F.Ideal J d) : c.C J := h.induction (P := fun J _ => c.C J) ((c.closed_const _).preimage continuous_fst) F.factor.const_van
theorem Ideal.on (h : F.Ideal J d) : On F.sites J := h.induction (P := fun J _ => On F.sites J) ((On.closed _ _).preimage continuous_fst) F.factor.on_van

theorem Ideal.inf_value (h : F.Ideal J d) : ∀ᶠ y in c.generic, ∀ φ, Profile φ → F.Ideal (J ⊓ F.value y φ) (d + mass φ) := by
  obtain ⟨x, m, t⟩ := mem_closure_iff_seq_limit.1 h
  choose D e using m
  have all := eventually_countable_forall.2 fun n => F.factor.van_add_graph (D n)
  filter_upwards [eventually_comap.1 all, Curve.fine] with y h f φ p
  refine mem_closure_of_tendsto ((t.fst_nhds.inf_nhds (F.tendsto_value_cut f p)).prodMk_nhds (t.snd_nhds.add p.tendsto_mass))
    (.of_forall fun n => ⟨D n + c.square.graph ⟨y, f⟩ (cut n φ), ?_⟩)
  dsimp only; rw [← e, h ⟨y, f⟩ rfl n _ (p.cut n), map_add, c.square.degree_graph ⟨y, f⟩ (p.cut n), F.value_eq f (p.cut n)]

theorem Ideal.rk_eq (h : F.Ideal J d) (o : F.Off A) (p : Profile ψ) (l : w ≤ F.width) :
    F.width * rk (F.Γ A ⊓ (J ⊓ F.K ψ ⊓ F.T w).pow ι) = h0 ⊥ A (w - d - mass ψ) := by
  have k {J d} (h : F.Ideal J d) : F.width * rk (F.Γ A ⊓ (J ⊓ F.T w).pow ι) = h0 ⊥ A (w - d) :=
    h.induction (P := fun J d => F.width * rk (F.Γ A ⊓ (J ⊓ F.T w).pow ι) = h0 ⊥ A (w - d)) (isClosed_eq (by fun_prop) (by fun_prop)) (F.rk_Γ_van o l)
  have dom {κ : Type} [Finite κ] {X : L.Sub κ} (h : c.C X) := c.eventually_dom (c.alg_of_const h)
  obtain ⟨y, i, v, _, _, _⟩ := (h.inf_value.and <| F.eventually_value.and <| (dom (F.const_Γ A)).and <| (dom h.const).and (dom (F.const_T w))).exists
  obtain ⟨_, e⟩ := v ψ p
  rw [sub_sub, ← k (i ψ p), ← y.emb.rk_eq (by in_class)]
  simp (disch := in_class) only [PHom.map_inf, PHom.map_pow]
  rw [e, y.map_const h.const, y.map_const (F.const_T w), y.map_const (F.const_Γ A)]

end

theorem rk_Γ_K (o : F.Off A) (p : Profile ψ) (l : w ≤ F.width) : F.width * rk (F.Γ A ⊓ (F.K ψ ⊓ F.T w).pow ι) = h0 ⊥ A (w - mass ψ) := by
  simpa using F.ideal_top.rk_eq o p l

theorem rk_K_T (p : Profile ψ) (l : w ≤ F.width) : F.width * rk (F.K ψ ⊓ F.T w) = max (w - mass ψ) 0 := by
  simpa using F.rk_Γ_K (Class.top (ι := Unit) _) p l
theorem rk_K (p : Profile ψ) : F.width * rk (F.K ψ) = max (F.width - mass ψ) 0 := by simpa using F.rk_K_T p le_rfl

theorem K_inf (p : Profile φ) (q : Profile ψ) (m : mass (φ ⊔ ψ) ≤ w) (l : w ≤ F.width) :
    F.K (φ ⊓ ψ) ⊓ F.T w = F.K φ ⊓ F.T w ⊔ F.K ψ ⊓ F.T w := by
  refine (F.eq_of_le (sup_le (inf_le_inf_right _ (F.K_anti (p.inf q) p inf_le_left)) (inf_le_inf_right _ (F.K_anti (p.inf q) q inf_le_right))) ?_).symm
  have r {χ} (h : Profile χ) (le : χ ≤ φ ⊔ ψ) := (F.rk_K_T h l).trans (max_eq_left (sub_nonneg.2 ((h.mass_mono (p.sup q) le).trans m)))
  have e := rk_sup_add_inf (F.K φ ⊓ F.T w) (F.K ψ ⊓ F.T w)
  rw [← inf_inf_distrib_right, ← F.K_sup p q] at e
  linear_combination r (p.inf q) inf_le_sup + r (p.sup q) le_rfl - r p le_sup_left - r q le_sup_right - F.width * e - p.mass_sup_add_inf q

end GaussianFoundations.Points.Axis
