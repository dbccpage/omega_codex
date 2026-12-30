import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.AmbientModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Flanders
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.SectionRanks

noncomputable section
namespace FormsAsCovers.Summit.Free
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Submodule RamanujanBound Model Model.Over Tests.Filtration

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {r : ℝ} (pos : 0 < r) {D U V : P → ℝ} {Q : ∀ n, Val (X.E n) → ℝ}

def core (D : P → ℝ) : Submodule Y.flat.Cᵐᵒᵖ (FreeAmbientModule Y pos) where
  carrier := {v | v = 0 ∨ ∃ U Q, X.Near U Q ∧ U ≤ D ∧ v ∈ pads Y pos Q}
  zero_mem' := .inl rfl
  add_mem' := by
    rintro v w (rfl | ⟨U, Q, h, l, m⟩) k
    · rwa [zero_add]
    obtain rfl | ⟨V, L, k, l', m'⟩ := k
    exacts [.inr ⟨U, Q, h, l, by rwa [add_zero]⟩,
      .inr ⟨_, _, h.sup k, sup_le l l', add_mem (pads_le Y pos h (h.sup k) le_sup_left m) (pads_le Y pos k (h.sup k) le_sup_right m')⟩]
  smul_mem' c _ := Or.imp (by rintro rfl; exact smul_zero c) fun ⟨U, Q, h, l, m⟩ => ⟨U, Q, h, l, smul_mem _ c m⟩

def rows (D : P → ℝ) : Submodule Y.flat.Cᵐᵒᵖ (FreeAmbientModule Y pos) := Rk.closure (core Y pos D)

variable {Y pos} {v : FreeAmbientModule Y pos} {s : Y.flat.Ring}

theorem rows_le (h : X.Near U Q) (l : D ≤ U) : rows Y pos D ≤ pads Y pos Q := (Rk.closure_mono (by
  rintro v (rfl | ⟨_, _, k, e, m⟩); exacts [zero_mem _, pads_le Y pos k h (e.trans l) m])).trans (saturated_pads Y pos Q).closure_eq.le

theorem rows_eq (h : X.Near U Q) : rows Y pos U = pads Y pos Q := (rows_le h le_rfl).antisymm fun _ m => Rk.le_closure (core Y pos U) (.inr ⟨U, Q, h, le_rfl, m⟩)

theorem smul_mem_core : s ∈ Y.flat.all.sec D → v ∈ core Y pos V → Y.flat.fn s • v ∈ core Y pos (D + V) := by
  rintro (rfl | ⟨_, _, a, k, h⟩) (rfl | ⟨_, _, b, l, m⟩)
  exacts [.inl (smul_zero _), .inl (by rw [map_zero, zero_smul]), .inl (smul_zero _),
    .inr ⟨_, _, Near.add a b, add_le_add k l, smul_mem_pads a b (.inr ⟨_, _, a, le_rfl, h⟩) m⟩]

theorem smul_mem_rows (h : s ∈ Y.flat.all.sec D) (m : v ∈ rows Y pos V) : Y.flat.fn s • v ∈ rows Y pos (D + V) :=
  (Rk.closure_comap (times pos (Y.flat.fn s)) (core Y pos (D + V))).le (Rk.closure_mono (fun _ m => smul_mem_core h m) m)

variable (Y pos) in
theorem exists_odd_pads (h : X.Near U Q) : ∃ t : Finset (FreeAmbientModule Y pos), span _ t = pads Y pos Q ∧ ∀ v ∈ t, ∀ c, emb Y.flat.C Y.flat.Fn c • v = MulOpposite.op (ev c) • v := by
  classical
  obtain ⟨t, m, e⟩ := exists_rest (isStable Y pos h) (κ_pos Y pos) (finite_pad Y Q)
  refine ⟨t.image fun z => vec Y pos (rest <| z ·), le_antisymm (span_le.2 (Finset.forall_mem_image.2 fun z i => ⟨_, m z i, rfl⟩)) ?_,
    Finset.forall_mem_image.2 fun z _ => mk₃_surjective.forall.2 fun c => ?_⟩
  · rw [← sup_bot_eq (span ..)]
    refine (saturated_bot Y pos).sup_of_field ⟨_, rfl⟩ ?_
    obtain ⟨W, k⟩ := exists_sub Y pos (span _ (t.image fun z => vec Y pos (rest <| z ·)))
    rw [sup_bot_eq, ← k, pads, Rk_sub]
    exact le_antisymm (e.le.trans' (Rk.anti_right (span_le.2 (Set.forall_mem_image.2 fun z i => k.ge (subset_span (Finset.mem_image_of_mem _ i)))))) zero_le
  rw [show ev (mk₃ c : Y.flat.C) = mk₃ (ev <| c ·) from move_mk₃ _ c, op_vec, show emb Y.flat.C Y.flat.Fn (mk₃ c) = _ from emb_mk₃ c, smul_vec]
  exact congrArg _ (funext fun q => by
    rw [(rest_spec ..).2.2.eq, map_smul, map_ev, inv_smul_eq_iff.2 (regroup_smul _).1.symm])

instance (D) [h : Fact (∃ U, IsConvex U ∧ D ≤ U)] : IsLat Y.flat.C (rows Y pos D) := by
  obtain ⟨U, c, l⟩ := h.out
  obtain ⟨Q, q⟩ := X.exists_near c
  obtain ⟨t, e, -⟩ := exists_odd_pads Y pos q
  exact (saturated_bot Y pos).isLat_of_fg (inf_of_le_right (rows_le (Y := Y) (pos := pos) q l) ▸ Saturated.fg_inf (Rk.closed_closure _) ⟨t, e⟩)

variable (Y pos) (H : (convex P).Convex)

abbrev module : Y.flat.Mod H := .mk' (fun a => .of _ (rows Y pos a))
  (fun a b x m => ModuleCat.ofHom ((times pos (Y.flat.fn (Y.flat.all.value x))).restrict fun _ k => sub_add_cancel b.1 a.1 ▸ smul_mem_rows (value_mem m) k))
  (fun _ _ _ _ _ _ => by ext; simp [add_smul]) (fun _ _ => by ext; simp) fun _ _ _ _ _ _ _ _ => by ext; simp [mul_smul]

variable {Y pos H} {a b : Deg H}

theorem mul_module (m : s ∈ Y.flat.all.sec ↑(b - a)) (v : rows Y pos a) : (mul (module Y pos H) a b s v).1 = Y.flat.fn s • v.1 := by
  rw [Over.mul, GrMod.mk'_act (hx := of_mem ..)]; simp [value_of m]

theorem isPlain : IsPlain (module Y pos H) := by
  refine ⟨fun a => have := Fact.mk (exists_convex_ge a); inferInstanceAs (IsLat _ (rows Y pos a)), fun a => ?_⟩
  obtain ⟨U, c, l⟩ := exists_convex_ge a
  obtain ⟨Q, q⟩ := X.exists_near c
  obtain ⟨t, e, odd⟩ := exists_odd_pads Y pos q
  obtain ⟨n, g, -, k⟩ := t.finite_toSet.fin_param
  rw [← k, ← range_comb] at e
  have act (c : Y.flat.C) (x : Fin n → Y.flat.C) : comb g (ev c • x) = emb _ Y.flat.Fn c • comb g x := by
    simp only [comb_apply, Finset.smul_sum, smul_comm (emb _ Y.flat.Fn c), fun j => odd _ (k.le ⟨j, rfl⟩), Pi.smul_apply, smul_eq_mul, MulOpposite.op_mul, mul_smul]
  obtain ⟨j, h⟩ := IsEven.quot (ρ := fun (c : Y.flat.C) (x : Fin n → Y.flat.C) => ev c • x) (c := id) (ι := .id) ⟨by simp, fun _ _ => rfl⟩ Function.surjective_id
    (ρ' := fun c => (times pos (emb _ _ c)).restrict (p := (comb g).range) (q := (comb g).range) (by rintro _ ⟨x, rfl⟩; exact ⟨_, act c x⟩))
    (f := (comb g).rangeRestrict) (by simp) fun c x => Subtype.ext (act c x)
  refine ⟨n, j ∘ₗ inclusion ((rows_le q l).trans e.ge), IsEven.sub (c := UltraPower.mk late) ⟨h.1, fun c => h.2 (.mk late c)⟩ (by simp) fun c v => Subtype.ext ?_⟩
  exact (mul_module (const_mem_sub c a) v).trans (congrArg (· • v.1) (Y.flat.fn_const c))

theorem isRegular : IsRegular (module Y pos H) := fun g c => by
  suffices ∀ g : Deg H, IsConvex g.1 → IsExactAt (Y.flat.all.axes H) (module Y pos H) g by
    simpa only [zero_smul, add_zero] using good_iff_exact.2 (fun n => this (g + n • _) (Divisors.add_mem c (nsmul_mem H.2 n))) 0
  intro g c v
  refine ⟨fun z => ?_, by rintro ⟨w, rfl⟩; exact koszul_koszul w⟩
  obtain ⟨_, ⟨L, x, l, par, rfl⟩, mem, e⟩ := (Y.flat.all.exists_params (g' := (convex P).polar H) H.2).choose_spec.2.1
  obtain ⟨Q, q⟩ := X.exists_near c
  have row (j : ℕ) : rows Y pos ↑(g + j • (Y.flat.all.axes H).h) = _ := rows_eq (q.add (Tests.Tower.near_nsmul l j))
  have val (v S) : (koszul (Y.flat.all.axes H) (module Y pos H) (g + ·.card • (Y.flat.all.axes H).h) v S).1 = ∑ i ∈ S, Koszul.sign i S • Y.flat.fn (x · i) • (v (S.erase i)).1 := by
    rw [koszul_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i k => congrArg (Koszul.sign i S • ·) ?_
    have : (convex P).polar H = g + S.card • (Y.flat.all.axes H).h - (g + (S.erase i).card • (Y.flat.all.axes H).h) := by
      rw [← Finset.card_erase_add_one k, succ_nsmul, ← add_assoc, add_sub_cancel_left]; rfl
    refine .trans ?_ (mul_module (this ▸ mem i) _)
    rw [Over.mul, ← this, show (Y.flat.all.axes H).x i = _ from e i]; rfl
  obtain ⟨w, m, k⟩ := koszul_pads par l q (c := (v · |>.1)) (fun S => (row _).le (v S).2) fun S => by rw [← val, z]; rfl
  exact ⟨fun S => ⟨w S, (row _).ge (m S)⟩, funext fun S => Subtype.ext ((val ..).trans (k S))⟩

theorem dim_module (c : IsConvex a.1) : Model.dim (module Y pos H) a = r * X.vol a := by
  obtain ⟨Q, q⟩ := X.exists_near c
  rw [← ENNReal.toReal_ofReal (mul_nonneg pos.le (vol_nonneg X c)), ← Rk_pads Y pos q, ← rows_eq q, ← Rk.top_bot_subtype]; rfl

theorem injective (m : s ∈ Y.flat.all.sec ↑(b - a)) (u : IsUnit (Y.flat.fn s)) : Function.Injective (mul (module Y pos H) a b s) :=
  fun v w e => Subtype.ext (u.smul_bijective.1 ((mul_module m v).symm.trans ((congrArg _ e).trans (mul_module m w))))

theorem thin_module (c : IsConvex a.1) (k : IsConvex b.1) : thin (module Y pos H) a b ≤ r * (X.vol (b.1 + a.1) - X.vol a) := by
  have fin a := ((isPlain (Y := Y) (pos := pos) (H := H)).isOver a).finite
  refine ((kernels_iff (r := 0) (fin _) (fin _) k).1 fun s m u => ?_).trans_eq ?_
  · rw [add_zero, ← sub_nonpos, ← ker_eq (fin _), LinearMap.ker_eq_bot.2 (injective (by rwa [add_sub_cancel_left]) (u.map _))]; simp
  rw [dim_module c, dim_module (a := a + b) (Divisors.add_mem c k), add_comm b.1, Submodule.coe_add]; ring

variable (Y pos H) in
@[simps] def sheaf : Y.flat.Sheaf H := ⟨module Y pos H, isPlain, isRegular, squeeze_zero' (.of_forall fun _ => thin_nonneg ..)
  (eventually_mem_nhdsWithin.mono fun θ p => thin_module H.2 (Divisors.smul_mem (le_of_lt p) H.2))
  (by simpa using! ((X.tendsto_vol H.2 H.2).sub_const (X.vol H)).const_mul r)⟩

variable (Y pos H) in
theorem isFree : (sheaf Y pos H).IsFree r := ⟨fun m u => injective m (u.map _), dim_module⟩

end FormsAsCovers.Summit.Free
