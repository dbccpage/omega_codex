import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.FamilySpan

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound
open FormsAsCovers.Summit.Products (xs relLength_nonneg relLength_eq_zero_of_le relLength_map_left relLength_mono₂ relLength_sup_le₂ relLength_sup_self relLength_triangle₂ relLength_map_le₂)
open Free (act act_act)

variable {F P α : Type} [OpField F] [Divisors P] {d k n : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} (T : NearSectionPair H S)
  {L : Flat fun _ => M} {a b : Deg H} {u v : ℝ × ℝ} {z : Y.flat.Fn} {r σ : ℝ} (N : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)) {U V : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)}

def Preserves (g : Deg H) (z : Y.flat.Fn) : Prop := z ∈ Y.wideSec g ∧ ∀ ⦃a b⦄, b - a = g → N a ≤ (N b).comap (act L a b z)

def swell (U : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)) (b : Deg H) := ⨆ x : {x : Subring.center Y.Ring // x.1 ∈ Y.all.sec ↑(b - a)}, U.map (act L a b (Y.steady x))

def Small (U : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)) : Prop := Tendsto (fun n : ℕ => xs (swell U (a + T.deg (n, n))) (N _) / n ^ 2) atTop (𝓝 0)

def generic (a : Deg H) : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a) := Rk.closure (⨆ U : {U : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a) // T.Small N U}, U)

variable (L) in
def Doubling (a : Deg H) : Prop := ∀ n : ℕ, 0 < n → ∃ x : Fin 2 × Fin 2 → Subring.center Y.Ring, (∀ j, (x j).1 ∈ Y.all.sec (T.deg (n, n))) ∧
  ⨆ j, (act L (a + T.deg (n, n)) (a + T.deg (↑(2 * n), ↑(2 * n))) (Y.steady (x j))).range = ⊤

variable {T N}

theorem Small.of {f : ℕ → ℝ} (t : Tendsto (fun n => f n / n ^ 2) atTop (𝓝 0)) (l : ∀ n : ℕ, xs (swell U (a + T.deg (n, n))) (N _) ≤ f n) : T.Small N U :=
  squeeze_zero (fun _ => div_nonneg (relLength_nonneg ..) (sq_nonneg _)) (fun n => div_le_div_of_nonneg_right (l n) (sq_nonneg _)) t

theorem Small.sup (h : T.Small N U) (k : T.Small N V) : T.Small N (U ⊔ V) := .of (by simpa only [← add_div, add_zero] using h.add k) fun n => by
  simp only [swell, Submodule.map_sup, iSup_sup_eq]; exact relLength_sup_le₂ ..

theorem Small.le (h : T.Small N U) : U ≤ T.generic N a := (le_iSup (fun U : {U // T.Small N U} => U.1) ⟨U, h⟩).trans (Rk.le_closure _)

theorem generic_mono {N'} (l : N ≤ N') : T.generic N ≤ T.generic N' := fun _ =>
  closure_le (saturated_closure _) (iSup_le fun U => (Small.of U.2 fun _ => relLength_mono₂ le_rfl (l _)).le)

theorem commute_steady (x : Subring.center Y.Ring) (z) : Commute (Y.steady x) z := by
  obtain ⟨y, rfl⟩ := mk₃_surjective z
  choose t e using fun q => show ∃ t, Y.fn t = y q from UltraPower.mk_surjective late (y q)
  rw [← funext e]; exact .symm (Commute.map (funext fun q => Subring.mem_center_iff.1 x.2 (t q)) Y.seq)

theorem swell_map (m : z ∈ Y.wideSec ↑(b - a)) (g) : swell (U.map (act L a b z)) (b + g) = (swell U (a + g)).map (act L _ _ z) := by
  simp only [swell, Submodule.map_iSup, ← Submodule.map_comp]
  refine iSup_subtype.trans (.trans ?_ iSup_subtype.symm)
  refine iSup_congr fun x => iSup_congr_Prop (by rw [add_sub_cancel_left, add_sub_cancel_left]) fun k => congrArg U.map (LinearMap.ext fun y => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, act_act L m (steady_mem (by simpa using k)), act_act L (steady_mem k) (by rwa [add_sub_add_right_eq_sub]),
    (commute_steady x z).eq]

theorem Preserves.generic {g} (h : Preserves N g z) : Preserves (T.generic N) g z := ⟨h.1, fun _ _ e => closure_le ((saturated_closure _).comap _) <| iSup_le fun U =>
  Submodule.map_le_iff_le_comap.1 <| Small.le <| .of U.2 fun _ => by
    rw [swell_map (e ▸ h.1), relLength_map_left]; exact relLength_mono₂ le_rfl (h.2 (by rwa [add_sub_add_right_eq_sub]))⟩

variable (kept : ∀ ⦃g : Deg H⦄ ⦃x : Subring.center Y.Ring⦄, x.1 ∈ Y.all.sec g → Preserves N g (Y.steady x))
include kept

theorem swell_le : swell (N a) b ≤ N b := iSup_le fun x => Submodule.map_le_iff_le_comap.2 ((kept x.2).2 rfl)

theorem small_self : T.Small N (N a) := .of (f := 0) (by simp) fun _ => (relLength_eq_zero_of_le (swell_le kept)).le

theorem le_generic : N ≤ T.generic N := fun _ => (small_self kept).le

variable (double : T.Doubling L a) (rate : Tendsto (fun n : ℕ => xs ⊤ (N (a + T.deg (n, n))) / n ^ 2) atTop (𝓝 σ))
include double rate

theorem Small.le_excess_of_small (pos : 0 < n) {U} (h : T.Small N (a := a + T.deg (n, n)) U) : σ ≤ xs ⊤ (N _ ⊔ U) / n ^ 2 := by
  let J (m : ℕ) := N (a + T.deg (m, m)) ⊔ swell U _
  have all (i : ℕ) : xs ⊤ (J (2 ^ i * n)) / (2 ^ i * n : ℕ) ^ 2 ≤ xs ⊤ (N _ ⊔ U) / n ^ 2 := by
    induction i with
    | zero =>
      rw [pow_zero, one_mul]; gcongr
      exact relLength_mono₂ le_rfl (sup_le_sup_left (le_iSup_of_le ⟨1, Y.all.one (by simp)⟩ fun x m => ⟨x, m, by simpa using Free.act_one L x⟩) _)
    | succ i k =>
      obtain ⟨x, m, onto⟩ := double (2 ^ i * n) (by positivity)
      rw [pow_succ' 2, mul_assoc]; generalize 2 ^ i * n = l at *
      grw [← k, excess_top_le_card_mul_of_range onto (A := J l) fun j => ?_]
      · exact le_of_eq (by simp; ring)
      have mem : (x j).1 ∈ Y.all.sec ↑(a + T.deg ((2 * l : ℕ), (2 * l : ℕ)) - (a + T.deg (l, l))) := by rw [add_sub_add_left_eq_sub, ← map_sub]; simpa [two_mul] using m j
      refine Submodule.map_le_iff_le_comap.2 (sup_le (((kept mem).2 rfl).trans (Submodule.comap_mono le_sup_left)) (iSup_le fun y => ?_))
      rintro _ ⟨v, k, rfl⟩
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨x j * y, by simpa using Y.all.mul mem y.2⟩ ⟨v, k, by
        rw [act_act L (steady_mem y.2) (steady_mem mem), ← RingHom.map_mul]; rfl⟩)
  have t := (rate.sub (h.comp (tendsto_sub_atTop_nat n))).comp (tendsto_atTop_mono (fun i => (Nat.lt_two_pow_self (n := i)).le.trans (Nat.le_mul_of_pos_right _ pos)) tendsto_id)
  refine le_of_tendsto (sub_zero σ ▸ t) ((eventually_gt_atTop 0).mono fun i p => le_trans ?_ (all i))
  have lt : n < 2 ^ i * n := lt_mul_left pos (Nat.one_lt_two_pow p.ne')
  obtain ⟨m, e⟩ : ∃ m, 2 ^ i * n = m := ⟨_, rfl⟩
  rw [Function.comp_apply, e, Function.comp_apply]; rw [e] at lt
  rw [show a + T.deg (n, n) + T.deg ((m - n : ℕ), (m - n : ℕ)) = a + T.deg (m, m) by rw [add_assoc, ← map_add]; simp [lt.le], sub_le_iff_le_add]
  grw [relLength_triangle₂ ⊤ (J m), add_div]
  exact add_le_add le_rfl (div_le_div₀ (relLength_nonneg ..) (by simp only [J, sup_comm (N _), relLength_sup_self, le_rfl]) (pow_pos (Nat.cast_pos.2 (by omega)) _) (by gcongr; omega))

theorem tendsto_generic : Tendsto (fun n : ℕ => xs (T.generic N (a + T.deg (n, n))) (N _) / n ^ 2) atTop (𝓝 0) := by
  classical
  refine squeeze_zero' (.of_forall fun _ => div_nonneg (relLength_nonneg ..) (sq_nonneg _)) ((eventually_gt_atTop 0).mono fun n p => ?_) (sub_self σ ▸ rate.sub_const σ)
  rw [relLength_eq_mass_sup_sub, sup_eq_left.2 (le_generic kept _), generic, mass_closure, div_le_iff₀ (by positivity), sub_le_iff_le_add]
  refine le_of_forall_lt fun _ lt => ?_
  obtain ⟨E, lt⟩ := exists_finite _ lt
  have k := (E.sup_induction (f := Subtype.val) (p := T.Small N) (.of (f := 0) (by simp) (by simp [swell, relLength_eq_zero_of_le])) (fun _ a _ => a.sup) fun U _ => U.2).le_excess_of_small kept double rate p
  rw [iSup_subtype, ← Finset.sup_eq_iSup] at lt; rw [le_div_iff₀ (by positivity)] at k; rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
  simp only [relLength_eq_mass_sup_sub, top_sup_eq] at k ⊢; linarith [mass_mono (le_sup_right (a := N (a + T.deg (n, n))) (b := E.sup Subtype.val))]

theorem Preserves.comap_le (h : Preserves N (a - b) z) (ker : Tendsto (fun n : ℕ => mass (act L (b + T.deg (n, n)) (a + T.deg (n, n)) z).ker / n ^ 2) atTop (𝓝 0))
    (x : Tendsto (fun n : ℕ => mass (N (a + T.deg (n, n))) / n ^ 2) atTop (𝓝 r)) (y : Tendsto (fun n : ℕ => mass (N (b + T.deg (n, n))) / n ^ 2) atTop (𝓝 r)) :
    (T.generic N a).comap (act L b a z) ≤ T.generic N b := by
  have t := (((tendsto_generic kept double rate).add ker).add x).sub y
  simp only [← add_div, ← sub_div, zero_add, sub_self] at t
  refine Small.le (.of t fun n => ?_)
  have k := mass_map (act L _ (a + T.deg (n, n)) z) (swell ((T.generic N a).comap (act L b a z)) (b + T.deg (n, n)) ⊔ N _)
  grw [relLength_eq_mass_sup_sub, relLength_eq_mass_sup_sub, ← k, mass_mono inf_le_right, mass_mono (Y := T.generic N (a + T.deg (n, n)) ⊔ N _) ?_]
  · linarith
  rw [Submodule.map_sup, ← swell_map h.1]
  exact sup_le_sup ((iSup_mono fun _ => Submodule.map_mono (Submodule.map_comap_le ..)).trans (swell_le fun _ _ m => (kept m).generic))
    (Submodule.map_le_iff_le_comap.2 (h.2 (add_sub_add_right_eq_sub ..)))

omit kept double rate
variable [Serves Y.C F] {𝒪 : Order Y.C F}

set_option maxHeartbeats 800000 in
theorem Clears.le_len [Fintype α] (c : T.Clears) (A : T.Frame L 𝒪 a k) (e : α → T.Letter M a) {Ω : Type} [OpField Ω] {φ : F →ₒ Ω} (W : Plane S φ T.reserved) {z w} (p : 0 ≤ u) (q : 0 ≤ v)
    (poly : S.IsPoly u z) (on : Lies T.reserved z) (unit : IsUnit z) (le : v + u + 1 ≤ w) :
    Mx.rk (mx A.G e) * area w + Fintype.card α * area v ≤ len (act L (a + T.deg (v + 1)) (a + T.deg (w + 1)) (up T.ι z)) + Fintype.card α * area w := by
  have w0 := (add_nonneg (add_nonneg q p) zero_le_one).trans le
  have m (x) : z • W.κ v x ∈ (W.κ w).range := (W.range w0).ge (S.O_le _ (S.O_mono (le_trans (le_of_eq (by abel)) le) (poly.mem (W.κ_mem q x))))
  choose f val using m
  obtain ⟨f, rfl⟩ : ∃ g : W.Γ v →ₗ[(Up Y.C)ᵐᵒᵖ] W.Γ w, ⇑g = f := ⟨⟨⟨f, fun _ _ => W.injective w0 (by simp [val])⟩, fun c x => W.injective w0 (by
    simp only [LinearMap.map_smul, val]; exact (times Y.C z).map_smul ..)⟩, rfl⟩
  have inj : Function.Injective (f.compLeft α) := Function.Injective.comp_left fun x y e => W.injective q (unit.smul_bijective.1 ((val x).symm.trans ((congrArg _ e).trans (val y))))
  have k := (len_comp (W.sum L e w) (f.compLeft α)).2.2
  rw [show W.sum L e w ∘ₗ f.compLeft α = act L _ _ (up T.ι z) ∘ₗ W.sum L e v from LinearMap.ext fun x => (W.sum_apply ..).trans <| .trans (b := ∑ i, act L _ _ (up T.ι z) (W.Ψ L (e i) v (x i)))
    (Finset.sum_congr rfl fun i _ => by
      rw [W.Ψ_apply L _ w0, W.Ψ_apply L _ q, ← c.π_act L (e i) p poly on (le_trans (le_of_eq (by abel)) (add_le_add le (le_refl 1))) (W.κ_mem q _)]
      exact congrArg _ (val _))
      ((congrArg _ (W.sum_apply L e x)).trans (map_sum ..)).symm, show len (f.compLeft α) = _ from .trans (congrArg ENNReal.toReal (by
      rw [← Submodule.map_top, ← Submodule.map_bot (f.compLeft α), Rk.map_eq inj])) (W.Rk_top q), W.Rk_top w0] at k
  rw [← rk_hom (up W.j)]
  linarith [(W.presents c A e).large w0, (len_comp (K := Up Y.C) (act L (a + T.deg (v + 1)) (a + T.deg (w + 1)) (up T.ι z)) (W.sum L e v)).1]

theorem Clears.tendsto_ker (c : T.Clears) (g : T.Generates L a) (A : T.Frame L 𝒪 a k) {Ω : Type} [OpField Ω] {φ : F →ₒ Ω} (W : Plane S φ T.reserved) {z} (p : 0 ≤ u) (poly : S.IsPoly u z)
    (on : Lies T.reserved z) (unit : IsUnit z) : Tendsto (fun n : ℕ => mass (act L (a + T.deg (n, n)) (a + T.deg (n, n) + T.deg u) (up T.ι z)).ker / n ^ 2) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (div_nonneg ENNReal.toReal_nonneg (sq_nonneg _)), fun ε pos => ?_⟩
  obtain ⟨r, e, -, -, frac⟩ := A.narrow one_pos (half_pos pos)
  have lt := frac.rk_le
  rw [rk_hom] at lt
  let α := Fin r
  have t := tendsto_diag (f := area) (r := 1) (by simpa using tendsto_ratio 0)
  filter_upwards [((((g.tendsto_dim A).add ((t (-u)).const_mul (Fintype.card α : ℝ))).sub ((t (-u)).const_mul (Mx.rk (mx A.G e)))).sub
    ((t 1).const_mul (Fintype.card α : ℝ))).eventually_lt_const (u := ε) (by linarith), eventually_ge_atTop 1] with n lt one
  simp only [← mul_div_assoc, ← add_div, ← sub_div] at lt
  refine lt.trans_le' (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  have k := c.le_len A e W (v := ((n : ℝ), (n : ℝ)) - 1) (w := ((n : ℝ), (n : ℝ)) - -u) p (sub_nonneg.2 (and_self_iff.2 (Nat.one_le_cast.2 one))) poly on unit (le_of_eq (by abel))
  rw [sub_add_cancel] at k
  generalize_proofs at k
  have e := (mass_map (act L (a + T.deg (n, n)) (a + T.deg (((n : ℝ), (n : ℝ)) - -u + 1)) (up T.ι z)) ⊤).trans (tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds)
  rw [Submodule.map_top, top_inf_eq] at e
  refine (mass_mono (Y := (act L _ (a + T.deg (((n : ℝ), (n : ℝ)) - -u + 1)) (up T.ι z)).ker) fun x m => ?_).trans (by change len _ + _ = _ at e; linarith)
  rw [LinearMap.mem_ker, ← one_mul (up T.ι z), ← act_act L (b := a + T.deg (n, n) + T.deg u) (by simpa using T.poly_mem p poly)
    (Y.wide.one ((T.nonneg zero_le_one).trans_eq (congrArg _ (by simp only [map_add, sub_neg_eq_add]; abel)))), LinearMap.mem_ker.1 m, LinearMap.map_zero]

theorem Clears.faithful (c : T.Clears) (g : T.Generates L a) (A : T.Frame L 𝒪 a k) {Ω : Type} [OpField Ω] {φ : F →ₒ Ω} (W : Plane S φ T.reserved) : T.Faithful L a := fun u s p _ h => by
  refine squeeze_zero (fun _ => div_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (fun n => div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    (c.tendsto_ker g A W p (Pads.IsPoly.one.mono p) (.of_fixed smul_one) isUnit_one)
  obtain ⟨y, e, t⟩ := (mem_wideSec (Divisors.unit_mem (zero_mem (units P)))).1 h.2
  have inj := e ▸ (Free.IsNarrow.bijective L ⟨t, e ▸ h.1⟩ (a + T.deg (n, n))).1
  rw [mass, ← Rk.map_eq inj, Submodule.map_bot]
  refine mass_mono (Submodule.map_le_iff_le_comap.2 fun x m => ?_)
  rwa [Submodule.mem_comap, LinearMap.mem_ker, map_one, act_act L (by simpa using h.2) (Y.wide.one (by simpa using T.nonneg p)), one_mul]

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
