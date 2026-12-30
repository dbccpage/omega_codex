import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.GenericTranslates
import Gln.GaussianModel.MaassForms.Line.Interpolation.Existence

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Fibres
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Rules

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {D : Class L} {ι : Type} [Finite ι] {δ ε : ℝ}

abbrev Embedding (D : Class L) (Ω : Lin) [Tensor Ω] := GaussianFoundations.PPoint D D Ω

abbrev classes (Z : GaussianFoundations.Flow) : HaarGroup := { carrier := Z }

instance : LocallyFree (classes Z) (classes Z) := (fun G : HaarGroup => (inferInstance : LocallyFree G G)) (classes Z)

instance : (thin (classes Z)).NeBot := (fun G : HaarGroup => (inferInstance : (thin G).NeBot)) (classes Z)

theorem far_le : Frozen.far Z ≤ Maass.far (classes Z) (classes Z) := by
  rw [far_self]
  exact (comap_mono atTop_le_cocompact).trans (comap_cocompact_le Z.continuous_pos)

theorem isProfile (α : Profile (classes Z)) : IsProfile (Z := Z) α := ⟨α.nonneg, α.integrable, α.hasCompactSupport⟩

theorem exists_cell {w : ℝ} (p : 0 < w) (d : 0 < δ) : ∃ α : Profile (classes Z), Thin (Z := Z) δ 1 α ∧ ∃ n : ℕ, w = n * α.mass := by
  obtain ⟨α, z, l, s⟩ := ((thin_ne_zero (G := classes Z)).and ((thin_le d).and (thin_support (Metric.closedBall_mem_nhds (1 : Z) d)))).exists
  have m := Divisor.mass_pos.2 z
  obtain ⟨n, big⟩ := exists_lt_nsmul m w
  rw [nsmul_eq_mul] at big
  have q := p.trans big
  have t := (div_pos p q).le
  refine ⟨(w / (n * α.mass)) • α, ⟨isProfile _, fun z => ?_, fun {z} h => s (subset_tsupport _ fun e => h (by simp [e]))⟩, n, ?_⟩
  · simpa [t] using (mul_le_of_le_one_left (α.nonneg z) ((div_le_one q).2 big.le)).trans (l z)
  · rw [Divisor.mass_smul, max_eq_left t, mul_left_comm, div_mul_cancel₀ _ q.ne']

variable (ξ : Embedding D Ω)

@[simps] def frame (F : Rules.Factor c.square) (k : ∀ φ, IsProfile φ → D (F.K φ)) : Maass.Frame Ω (classes Z) (classes Z) where
  K E := ξ (F.K E)
  width := F.width
  unit := F.width⁻¹
  sites := F.sites
  unit_pos := inv_pos.2 F.width_pos
  countable := F.countable
  on_K E := ξ.on (k _ (isProfile E)) (F.on_K _)
  rk_K E := by rw [ξ.rk_eq (k _ (isProfile E)), eq_inv_mul_iff_mul_eq₀ F.width_pos.ne', F.rk_K (isProfile E), Divisor.mass_eq_integral]; rfl
  K_sup E E' := by rw [← ξ.map_inf (k _ (isProfile E)) (k _ (isProfile E')), ← F.K_sup (isProfile E) (isProfile E')]; rfl

section
variable {X : L.Sub Unit} {Y : Ω.Sub Unit} (a : c.Alg X) (b : Bdl X) (tr : ∀ u, D (c.tr u X))
include a b tr

theorem interpolates (F : Rules.Factor c.square) (k : ∀ φ, IsProfile φ → D (F.K φ)) (γ : D (F.Γ X)) (o : On F.sitesᶜ X) (l : ht X / F.width < δ) :
    ∃ α, (frame ξ F k).Interpolates α (Frozen.far Z) (fun u => ξ (c.tr u X)) (rk X) δ (ξ (F.Γ X)) := by
  have w := F.width_pos
  obtain ⟨η, p, val⟩ := F.values a o _ (mul_pos ((div_nonneg (ht_nonneg b) w.le).trans_lt l) (inv_pos.2 w))
  obtain ⟨α, thin, n⟩ := exists_cell (Z := Z) w p
  refine ⟨α, far_le, w, n, ?_, ?_, .of_forall fun u => ⟨ξ.on (tr u) (c.on_tr u o), by simp [ξ.rk_eq (tr u)], ?_⟩⟩
  · change _ ≤ ξ (F.K 0); simp
  · have := (le_h0_bot b le_rfl F.width).trans (F.rk_Γ X ⟨c.reg_of_alg a, o⟩).ge
    rw [div_lt_iff₀ w] at l
    rw [frame_unit, frame_width, inv_mul_cancel₀ w.ne', ξ.rk_eq γ]; nlinarith
  · have e : ⇑(α.about (P := classes Z) u) = Z.shift u α := funext fun z => Divisor.about_group_apply α u z
    have m := k _ (thin.1.shift u)
    have const : c.C (F.Γ X) := F.const_Γ X
    have al : c.Alg (F.K α) := F.alg_K α
    rw [frame_K, e, ← ξ.map_sup m (tr u)]
    refine (ξ.exc_point_le₂ γ (D.sup m (tr u))).trans ?_
    rw [← show c.tr u _ = _ from F.tr_K thin.1 u, ← (c.tr u).map_sup al a, ← c.tr_const (u := u) const, (c.tr u).exc_apply_apply (c.alg_of_const const) (Class.sup _ al a),
      Divisor.mass_eq_integral, ← mul_assoc]
    exact val α thin

theorem lemma_43_1 (F : ℕ → Rules.Factor c.square) (wide : Tendsto (fun n => (F n).width) atTop atTop) (k : ∀ n φ, IsProfile φ → D ((F n).K φ))
    (γ : ∀ n, D ((F n).Γ X)) (x : ∀ n, On (F n).sitesᶜ X) (y : ∀ n, On (F n).sitesᶜ Y) :
    ∃ r, Tendsto (fun u => exc (ξ (c.tr u X)) Y) (Frozen.far Z) (𝓝 r) ∧ Tendsto (fun n => exc (ξ ((F n).Γ X)) Y) atTop (𝓝 r) := by
  have near {ε} (e : 0 < ε) : ∀ᶠ n in atTop, ∀ᶠ u in Frozen.far Z, dist (exc (ξ (c.tr u X)) Y) (exc (ξ ((F n).Γ X)) Y) < ε := by
    filter_upwards [(wide.const_div_atTop (ht X)).eventually_lt_const (div_pos e three_pos)] with n l
    obtain ⟨α, h⟩ := interpolates ξ a b tr (F n) (k n) (γ n) (x n) l
    filter_upwards [h.eventually_excess_le₂ (y n), h.eventually_le_excess (y n)] with u hi lo
    rw [frame_unit, frame_width, inv_mul_cancel₀ (F n).width_pos.ne', div_one] at hi lo
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨r, t⟩ := exists_tendsto_of_near fun ε e => (near e).exists.elim fun _ h => ⟨_, h⟩
  refine ⟨r, t, Metric.tendsto_nhds.2 fun ε e => (near (half_pos e)).mono fun n h => ?_⟩
  exact dist_comm r _ ▸ (le_of_tendsto (t.dist tendsto_const_nhds) (h.mono fun _ => le_of_lt)).trans_lt (half_lt_self e)

end

variable (c) in
def parts : Filter (Class L) := map (·.Dom) c.generic ⊔ 𝓟 {c.Alg}

instance : CountableInterFilter (parts c) := by unfold parts; infer_instance

theorem eventually_parts {p : Class L → Prop} : (∀ᶠ D in parts c, p D) ↔ (∀ᶠ y in c.generic, p y.Dom) ∧ p c.Alg := by simp [parts]

theorem parts_tr {X : L.Sub ι} (a : c.Alg X) : ∀ᶠ D : Class L in parts c, ∀ u, D (c.tr u X) :=
  eventually_parts.2 ⟨(c.eventually_dom a).mono fun y h u => y.dom_tr u h, fun u => c.alg_tr u a⟩

theorem parts_mem {X : L.Sub ι} (a : c.Alg X) : ∀ᶠ D : Class L in parts c, D X := (parts_tr a).mono fun _ h => by simpa using h 1

variable (c D) in
def HasGenericType (X : L.Sub ι) : Prop := ∀ {Ω : Lin} [Tensor Ω] (ξ ξ' : Embedding D Ω), (∀ ⦃κ : Type⦄ [Finite κ] ⦃C : L.Sub κ⦄, c.C C → ξ C = ξ' C) →
  ∀ Y, ∃ r, Tendsto (fun u => exc (ξ (c.tr u X)) Y) (Frozen.far Z) (𝓝 r) ∧ Tendsto (fun u => exc (ξ' (c.tr u X)) Y) (Frozen.far Z) (𝓝 r)

theorem eventually_hasGenericType {X : L.Sub ι} (a : c.Alg X) (b : Bdl X) : ∀ᶠ D in parts c, HasGenericType c D X := by
  cases isEmpty_or_nonempty ι
  · refine .of_forall fun D Ω _ _ _ _ Y => ⟨0, ?_⟩
    have z (A : Ω.Sub ι) : exc A Y = 0 := le_antisymm ((excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simp))) (exc_nonneg ..)
    simp [z]
  obtain ⟨S, s, o⟩ := exists_on X
  obtain ⟨Φ, p, φ, oΦ⟩ := c.C.ample.exists_packing ι s
  obtain ⟨T, sub, t, oT⟩ := On.exists_countable oΦ
  choose F wide dis using fun n : ℕ => c.square.exists_factor (s.union t) n
  have aφ := c.alg_of_const φ
  have a' : c.Alg (pack Φ X) := Class.pack _ aφ a
  have k n : ∀ᶠ D : Class L in parts c, ∀ φ, IsProfile φ → D ((F n).K φ) := eventually_parts.2 ⟨(c.eventually_dom_separable (F n).isSeparable_K
    (by rintro _ ⟨φ, -, rfl⟩; exact (F n).alg_K φ)).mono fun y h φ p => h _ ⟨φ, p, rfl⟩, fun φ _ => (F n).alg_K φ⟩
  filter_upwards [parts_tr a, parts_tr a', parts_mem aφ, eventually_countable_forall.2 k,
    eventually_countable_forall.2 fun n => parts_mem (c.alg_of_const ((F n).const_Γ (pack Φ X)))] with D tr tr' dφ k γ Ω _ ξ ξ' same Y
  obtain ⟨g, U, fix, -, -, new, oY⟩ := exists_perm_fresh s (t.union (Set.countable_iUnion fun n => (F n).countable)) Y
  rw [Set.disjoint_union_left, Set.disjoint_iUnion_left] at new
  have key (ξ : Embedding D Ω) : ∃ r, Tendsto (fun u => exc (ξ (c.tr u X)) Y) (Frozen.far Z) (𝓝 (r * Nat.card ι)) ∧
      Tendsto (fun n => exc (ξ ((F n).Γ (pack Φ X))) (pack (ξ Φ) (perm g Y))) atTop (𝓝 r) := by
    have oξ := ξ.on dφ oT
    refine (lemma_43_1 ξ a' (Bdl.pack (c.C.bundle_of_constant φ) b) tr' F (tendsto_atTop_mono wide tendsto_natCast_atTop_atTop) k γ
      (fun n => On.mono (Class.pack _ (On.inr oT) (On.inl o)) (dis n).subset_compl_right) fun n => Class.pack _ (On.mono (On.inr oξ) (dis n).subset_compl_right)
        (On.mono oY ((Set.disjoint_union_left.1 (dis n)).1.union_left (new.2 n).symm).subset_compl_right)).imp fun r h => ⟨(h.1.mul_const _).congr fun u => ?_, h.2⟩
    have ou := c.on_tr u o
    have e : c.tr u (pack Φ X) = pack Φ (c.tr u X) := by simp (disch := in_class) only [pack, PHom.map_map, PHom.map_inf, PHom.map_comap, c.tr_const φ]
    rw [e, ξ.map_pack dφ p (tr u) (On.indep_compl ou oΦ), (ξ.isPacking dφ p).excess_pack_eq_div_card (ξ.indep (tr u) dφ (On.indep_compl ou oΦ))
      (On.indep_compl oξ (On.mono oY ((Set.subset_compl_iff_disjoint_left.1 sub).union_left new.1.symm).subset_compl_right)).symm,
      div_mul_cancel₀ _ (Nat.cast_pos.2 Nat.card_pos).ne', ← (perm g).excess_hom_eq _ Y, On.fixed (ξ.on (tr u) ou) fix]
  obtain ⟨r, h, l⟩ := key ξ; obtain ⟨r', h', l'⟩ := key ξ'
  simp only [same φ, same ((F _).const_Γ _)] at l
  exact ⟨_, h, tendsto_nhds_unique l l' ▸ h'⟩

theorem generic {X : L.Sub ι} (a : c.Alg X) : ∀ᶠ D in parts c, HasGenericType c D X := by
  obtain ⟨B, (b : ∀ n, c.Expr (B n)), t⟩ := mem_closure_iff_seq_limit.1 a
  filter_upwards [parts_tr a, eventually_countable_forall.2 fun n => (parts_tr (c.alg_of_expr (b n))).and
    (eventually_hasGenericType (c.alg_of_expr (b n)) (c.isBundle_of_expr (b n)))] with D tr h Ω _ ξ ξ' same Y
  suffices ∃ r, Tendsto (Sum.elim (fun u => exc (ξ (c.tr u X)) Y) fun u => exc (ξ' (c.tr u X)) Y) (map .inl (Frozen.far Z) ⊔ map .inr (Frozen.far Z)) (𝓝 r) from
    this.imp fun r => tendsto_sup.1
  refine exists_tendsto_of_near fun ε e => ?_
  obtain ⟨n, d⟩ := (Metric.tendsto_nhds.1 t _ (half_pos e)).exists
  have near (ξ : Embedding D Ω) {r} (t : Tendsto (fun u => exc (ξ (c.tr u (B n))) Y) (Frozen.far Z) (𝓝 r)) :
      ∀ᶠ u in Frozen.far Z, dist (exc (ξ (c.tr u X)) Y) r < ε := (Metric.tendsto_nhds.1 t _ (half_pos e)).mono fun u l => by
    grw [dist_triangle _ (exc (ξ (c.tr u (B n))) Y), l, Real.dist_eq, Frozen.abs_excess_sub_le₄, ξ.dist_le (tr u) ((h n).1 u),
      (c.tr u).dist_eq a (c.alg_of_expr (b n)), dist_comm, d]; simp
  exact ((h n).2 ξ ξ' same Y).imp fun r t => ⟨near ξ t.1, near ξ' t.2⟩

variable (c) in
theorem exists_part {P : Class L} (n : P.IsCountable) (l : P ≤ c.Alg) : ∃ y : c.Point, y.Fine ∧ P ≤ y.Dom ∧ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : L.Sub ι⦄, P X → c.C Y →
    Tendsto (fun u => exc (y (c.tr u X)) Y) (Frozen.far Z) (𝓝 (exc X Y)) := by
  obtain ⟨y, h, fine⟩ := (eventually_parts.1 (eventually_countable_forall.2 fun k : ℕ => (eventually_countable_ball (n (Fin k))).2 fun X m =>
    (parts_mem (l m)).and (generic (l m)))).1.and Curve.fine |>.exists
  have dom : P ≤ y.Dom := fun ι _ X m => by simpa using Class.reindex _ (e := (Finite.equivFin ι).symm) (h _ _ (P.reindex (e := Finite.equivFin ι) m)).1
  refine ⟨y, fine, dom, fun ι _ X Y m const => ?_⟩
  let e := Finite.equivFin ι
  obtain ⟨r, t, t'⟩ := (h _ _ (P.reindex (e := e) m)).2 (.ofPEmb y.emb le_rfl fun g X _ => y.map_perm g X) (.ofPEmb (.id _) le_rfl fun _ _ _ => rfl)
    (fun _ _ _ => y.map_const) (Y.reindex e)
  simp only [GaussianFoundations.PPoint.ofPEmb_apply, (c.tr _).map_reindex e (l m), y.emb.map_reindex e (y.dom_tr _ (dom m)), excess_reindex] at t t'
  rwa [tendsto_nhds_unique t' ((tendsto_const_nhds (x := exc X Y)).congr fun u => ?_)] at t
  rw [← (c.tr u).exc_apply_apply (l m) (c.alg_of_const const), c.tr_const const]; exact (excess_reindex ..).symm

end Maass.Legs.ReciprocityClassField.Fibres
