import Gln.GaussianModel.MaassForms.Descent.Defs
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} (v : C.Var)
  {ι : Type} [Finite ι] {k : SubField Ω} {A : Ω.Sub ι} {T : Frame Ω G P} {x : P}

theorem mem_of_near (h : ∀ ε > 0, ∃ X, k X ∧ dist A X ≤ ε) : k A :=
  (k.closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => (h _ (half_pos p)).imp fun _ a => ⟨a.1, by linarith [a.2]⟩)

variable (k x) in
def rationalField : SubField Ω :=
  let Mem {ι : Type} [Finite ι] (A : Ω.Sub ι) := v.field A ∧ ∀ ε > 0, ∀ᶠ g in farAt G x, ∃ X, k X ∧ dist (v.val (g • x) A) X ≤ ε
  have near {ι : Type} [Finite ι] {A : Ω.Sub ι} {B : P → Ω.Sub ι} (a : v.field A) (t : Tendsto (fun y => dist (v.val y A) (B y)) (far G P) (𝓝 0))
      (h : ∀ ε > 0, ∀ᶠ g in farAt G x, ∃ X, k X ∧ dist (B (g • x)) X ≤ ε) : Mem A := ⟨a, fun ε p => by
    filter_upwards [h _ (half_pos p), (t.eventually_le_const (half_pos p)).comap (· • x : G → P)] with g ⟨X, m, d⟩ e
    exact ⟨X, m, by linarith [dist_triangle (v.val (g • x) A) (B (g • x)) X]⟩⟩
  { Mem
    top := ⟨v.field.top, fun ε p => .of_forall fun g => ⟨⊤, k.top, by simp [v.val_const _ v.const.top, p.le]⟩⟩
    inf := fun a b => near (v.field.inf a.1 b.1) (v.tendsto_val_inf a.1 b.1) fun ε p => by
      filter_upwards [a.2 _ (half_pos p), b.2 _ (half_pos p)] with g ⟨X, m, d⟩ ⟨Y, n, e⟩
      exact ⟨X ⊓ Y, k.inf m n, (dist_inf_inf ..).trans (by linarith)⟩
    map := fun a => near (v.field.map a.1) (v.tendsto_val_map a.1 _) fun ε p =>
      (a.2 ε p).mono fun g ⟨X, m, d⟩ => ⟨_, k.map m, (dist_map_le ..).trans d⟩
    comap := fun a => near (v.field.comap a.1) (v.tendsto_val_comap a.1 _) fun ε p =>
      (a.2 ε p).mono fun g ⟨X, m, d⟩ => ⟨_, k.comap m, (dist_comap_le ..).trans d⟩
    closed := fun ι _ => isClosed_of_closure_subset fun A c => by
      have a : v.field A := (v.field.closed ι).closure_subset (closure_mono (fun _ h => h.1) c)
      refine ⟨a, fun ε p => ?_⟩
      obtain ⟨B, b, e⟩ := Metric.mem_closure_iff.1 c _ (half_pos p)
      exact (b.2 _ (half_pos p)).mono fun g ⟨X, m, d⟩ =>
        ⟨X, m, by linarith [dist_triangle (v.val (g • x) A) (v.val (g • x) B) X, (v.val (g • x)).dist_le a b.1]⟩
    perm_mem := fun s _ a => ⟨v.field.perm_mem s a.1, fun ε p => (a.2 ε p).mono fun g ⟨X, m, d⟩ =>
      ⟨_, k.perm_mem s m, by rwa [(v.val _).map_perm s a.1, Emb.dist_eq]⟩⟩ }

theorem rationalField_iff : rationalField v k x A ↔ v.field A ∧ ∀ ε > 0, ∀ᶠ g in farAt G x, ∃ X, k X ∧ dist (v.val (g • x) A) X ≤ ε := .rfl

variable {v}

theorem Reads.rationalField {k₀ : Lin} [Tensor k₀] [Complete k₀] {j : SitedFieldEmbedding k₀ Ω} {b} (h : Reads v j x A b) : rationalField v j.range x A :=
  ⟨h.field, fun _ p => (h.tendsto.eventually_le_const p).mono fun _ d => ⟨_, j.range_self _, d⟩⟩

theorem tendsto_mul_farAt' (u : G) (x : P) : Tendsto (u * ·) (farAt G x) (farAt G x) :=
  tendsto_comap_iff.2 (((tendsto_smul_far u).comp tendsto_comap).congr fun g => (mul_smul u g x).symm)

theorem rationalField_tr (h : rationalField v k x A) (u : G) : rationalField v k x (v.tr u A) :=
  ⟨v.field_tr u h.1, fun ε p => by simpa only [v.val_tr _ _ h.1, mul_smul] using (tendsto_mul_farAt' u x).eventually (h.2 ε p)⟩

theorem rational_sections (h : rationalField v k x A) (m : T ∈ v.frames) (o : On T.sitesᶜ A) (r : T.Over k x) : k (v.Γ T A) := by
  classical
  refine mem_of_near fun ε p => ?_
  obtain ⟨M, c⟩ := v.dist_inf_mark_sections_le m (v.dom_iff.2 ⟨h.1, o⟩) (half_pos p)
  obtain ⟨α, c, a, a'⟩ := ((c (|M| + 1)).and (thin_mass_pos.and (tendsto_mass_thin.eventually_le_const one_pos))).exists
  let n := ⌈|M| / α.mass⌉₊
  have : (farAt G x).NeBot := let ⟨g, t⟩ := exists_tendsto_far G x; (tendsto_comap_iff.2 t : Tendsto g atTop (farAt G x)).neBot
  obtain ⟨δ, pδ, hδ⟩ := exists_pos_mul_lt (half_pos p) n
  obtain ⟨y, hy, d⟩ := Divisor.exists_disjoint_cells α (p := fun y => k (T.K (α.about y)) ∧ ∃ X, k X ∧ dist (v.val y A) X ≤ δ)
    (tendsto_comap.frequently ((h.2 δ pδ).mono fun g e => ⟨Divisor.about_about α g x ▸ r _, e⟩).frequently)
  have inj : y.Injective := fun i j e => by_contra fun ne => by
    have := d ne; simp only [e, disjoint_self] at this
    exact a.ne' (by simpa using congrArg Divisor.mass this)
  specialize c ((Finset.range n).map ⟨y, inj⟩) (by
    simp only [Finset.coe_map]; rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ ne; exact d (by rintro rfl; exact ne rfl)) (by
    rw [Finset.card_map, Finset.card_range]
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (a := |M| / α.mass) (by positivity)) a
    rw [add_mul, div_mul_cancel₀ _ a.ne'] at this
    exact ⟨(le_abs_self M).trans ((div_le_iff₀ a).1 (Nat.le_ceil _)), by linarith⟩)
  choose hK X hX e using hy
  have z : k (T.K 0) := by simpa using r 0
  refine ⟨(T.K 0).pow ι ⊓ (Finset.range n).inf fun i => T.mark (α.about (y i)) (X i), by unfold Frame.mark; in_class, ?_⟩
  have sum (n : ℕ) : dist ((Finset.range n).inf fun i => T.mark (α.about (y i)) (v.val (y i) A))
      ((Finset.range n).inf fun i => T.mark (α.about (y i)) (X i)) ≤ n * δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.range_add_one, Finset.inf_insert]
      have : dist (T.mark (α.about (y n)) (v.val (y n) A)) (T.mark (α.about (y n)) (X n)) ≤ δ :=
        (dist_sup_sup ..).trans (by simpa using (dist_inf_inf _ _ _ _).trans (by simpa using e n))
      exact (dist_inf_inf ..).trans (by push_cast; linarith)
  rw [Finset.inf_map] at c
  exact (dist_triangle_left _ _ _).trans ((add_le_add c ((dist_inf_inf ..).trans (by simpa using! (sum n).trans hδ.le))).trans (add_halves ε).le)

theorem mem_of_sections (r : k.Rich) (a : v.Subbundle₃ A)
    (h : ∀ w, ∀ R : Set Site, R.Countable → On R A → ∃ T ∈ v.frames, T.width = w ∧ Disjoint T.sites R ∧ T.Over k v.pt ∧ k (v.Γ T A)) : k A := by
  refine mem_of_near fun ε p => ?_
  obtain ⟨R, cR, o⟩ := exists_on A
  obtain ⟨W, d⟩ := v.dist_Γ_val a p
  obtain ⟨T, m, w, j, t, g⟩ := h (max W 1) R cR o
  obtain ⟨α, d, μ, μ'⟩ := (d.and (thin_mass_pos.and (tendsto_mass_thin.eventually_le_const one_pos))).exists
  specialize d T m (by simp [w]) (On.compl o j) v.pt
  have w1 : 1 ≤ T.width := by simp [w]
  have e : rk (T.K 0) - rk (T.K (α.about v.pt)) = T.unit * α.mass := by
    rw [T.rk_K_of_le (by simp; linarith), T.rk_K_of_le (by simp; linarith)]; simp; ring
  have pos := mul_pos T.unit_pos μ
  obtain ⟨c, i, n⟩ := r.exists_cancel (Nullstellensatz.Constants.le_baseConstantPart (t α)) (E := T.K 0) (by simpa using t 0)
    ((T.K_le _).lt_of_ne fun z => by rw [z] at e; linarith) T.countable (T.on_K _) (T.on_K _) cR
  refine ⟨c.down (v.Γ T A), i.down (t α) g, ?_⟩
  rw [dist_comm, c.dist_down_off (On.compl (v.on_Γ T o) (c.disjoint.symm.union_right n)) (On.compl o (j.union_left n)), e, div_le_iff₀ pos,
    inf_eq_left.2 (v.Γ_le ..), ← mul_assoc]
  rwa [v.val_pt (v.mem_field_of_bdl a), Frame.mark, sup_comm _ (A ⊓ _)] at d

end Maass.Descent
