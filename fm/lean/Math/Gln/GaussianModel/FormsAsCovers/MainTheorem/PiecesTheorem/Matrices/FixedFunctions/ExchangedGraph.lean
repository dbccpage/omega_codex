import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.Defs

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Matrix
open GaussianFoundations.TestsBoundedBy (spare)

local notation "I" => ℕ × ℕ × ℕ

variable {K F α β : Type} [OpField K] [OpField F] [Consts K F] [Fintype α] [Fintype β] {v : ℝ × ℝ} {ε : ℝ} {x y : Up F} {g : 𝔖} {T : Set Site}

theorem spare_ev (g : 𝔖) (a : K) : spare g • ev a = ev (g • a) := (move_smul TestsBoundedBy.even (by simp) a).symm

theorem smul_emb (g : 𝔖) (c : K) : g • emb K F c = emb K F (g • c) := (map_smul (emb K F) g c).symm

theorem vec_spare (g : 𝔖) {z w : I → F} (e : vec K z = vec K w) : vec K (spare g • z ·) = vec K (spare g • w ·) := by
  obtain ⟨y, a, p, k, e⟩ := vec_eq_zero.1 ((map_sub ..).trans (sub_eq_zero.2 e))
  refine vec_eq_vec (vec_eq_zero.2 ⟨(g • y ·), (spare g • a ·), null_mono p (by simp), null_mono k (by simp), fun q => ?_⟩)
  obtain ⟨u, t, e⟩ := e q
  exact ⟨spare g • u, spare g • t, by beta_reduce; rw [← smul_sub, ← Pi.sub_apply, e, smul_add, smul_mul', smul_mul', spare_ev, smul_emb]⟩

theorem comb_mulVec (E : α → F) (Z : α → β → K) (w : β → K) : comb K (ev <| E ·) (fun l => ∑ k, ev (Z l k) * w k) = ∑ k, ev (comb K E (Z · k)) * emb K F (w k) := by
  simp only [comb_eq, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc, map_ev]; exact Finset.sum_comm

namespace Pads
variable (S : Pads K F)

structure Spans (v : ℝ × ℝ) (X u : I → F) (Z : ∀ q, Fin 2 × Fin (S.n q) → Fin 2 × Fin (S.n q) → K) : Prop where
  null : mk₃ u = 0
  deg (q a b) : S.V q v * Z q a b = Z q a b
  dvd (q k) : u q ∣ X q * comb K (S.E q) (fun l => Z q (0, l) k) - comb K (S.E q) fun l => Z q (1, l) k
  span {c d} : S.Has v c → S.Has v d → mk₃ X • S.out c = S.out d → ∃ w : ∀ q, _ → K, S.out (fun q l => ∑ k, ev (Z q (0, l) k) * (od (corner K (S.κ q)) * w q k)) = S.out c

theorem exists_spans (v X) : ∃ u Z, S.Spans v X u Z := by
  classical
  obtain ⟨n, a, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Saturated.fg_inf ((S.saturated v).comap (times K (mk₃ X))) (S.upTo_fg v))
  choose c has ec using fun b => (e.le (Submodule.subset_span ⟨b, rfl⟩)).1
  choose d has' ed using fun b => (e.le (Submodule.subset_span ⟨b, rfl⟩)).2
  obtain ⟨u, t, null, one, dvd⟩ := exists_share (K := K) (z := fun b q => ev (X q) * comb K (ev <| S.E q ·) (c b q) - comb K (ev <| S.E q ·) (d b q)) fun b =>
    (map_sub (vec K) (fun q => ev (X q) * comb K (ev <| S.E q ·) (c b q)) _).trans (sub_eq_zero.2 ((smul_vec ..).symm.trans ((congrArg (mk₃ X • ·) (ec b)).trans (ed b).symm)))
  let s (q) (p : Fin 2 × Fin (S.n q)) := ![X q, -1] p.1 * S.pad q v p.2
  choose Q _ eQ using fun q => Mx.saturated_iff_img.1 ((Free.saturated_ideal (K := K) (u q)).comap (comb K (s q)))
  have mem (b q) : (fun p : Fin 2 × _ => ![c, d] p.1 b q p.2 * t q) ∈ Mx.img ((Q q).map ev) := by
    refine Submodule.span_le.2 ?_ (Free.mem_span_ev (s := s q) (y := u q) ?_)
    · rintro _ ⟨c, m, rfl⟩
      obtain ⟨c, rfl⟩ := (eQ q).le m
      exact ⟨ev ∘ c, funext fun i => (RingHom.map_mulVec ev (Q q) c i).symm⟩
    · have := dvd b q
      rw [← comb_pad (has b q), ← comb_pad (has' b q)] at this
      simpa [s, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, mul_assoc, sub_mul, ← sub_eq_add_neg] using this
  choose w mem using mem
  refine ⟨u, fun q a b => S.V q v * Q q a b, null, fun q _ _ => by rw [← mul_assoc, S.nested q le_rfl], fun q k => ?_, fun {x y} hx hy eq => ?_⟩
  · simpa [s, pad, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, ← sub_eq_add_neg] using
      (eQ q).ge (show (Q q · k) ∈ _ from ⟨Pi.single k 1, by rw [Mx.lin_apply, mulVec_single_one]; rfl⟩)
  obtain ⟨r, sum⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (e.ge (show S.out x ∈ _ from ⟨⟨x, hx, rfl⟩, y, hy, eq.symm⟩))
  have val (b) : r b • a b = S.out fun q => op (t q * rep (r b).unop q) • c b q := by
    rw [← op_out S fun q => t q * rep (r b).unop q, ← Pi.mul_def, RingHom.map_mul, one, mk_rep, one_mul, ec, op_unop]
  refine ⟨fun q k => ∑ b, w b q k * rep (r b).unop q, ?_⟩
  simp only [← sum, val, ← map_sum]
  refine congrArg _ (funext₂ fun q l => ?_)
  simp only [Finset.mul_sum, Finset.sum_apply]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [Pi.smul_apply, op_smul_eq_mul, ← has b q l, mul_assoc, ← mul_assoc (c b q l), ← show ∑ k, ev (Q q (0, l) k) * w b q k = c b q l * t q from congrFun (mem b q) (0, l)]
  simp only [cut, Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc, (evenEmbedding_apart_oddEmbedding (Q q _ _) _).commute.left_comm]

end Pads

theorem Pads.Spans.copy {S : Twin K F} {X u Z} (h : S.Spans v X u Z) (fix : ∀ t ∈ S.A, g t = t) (e : g • X = X) : S.Spans v X (g • u) (g • Z) := by
  have cut {g : 𝔖} (fix : ∀ t ∈ S.A, g t = t) (q) : spare g • S.cut q v = S.cut q v := by
    rw [Pads.cut, smul_mul', spare_ev, (S.lies_V ..).fixed fix, (lies_range_odd_oddEmbedding _).fixed (by simp)]
  have out {g : 𝔖} (fix : ∀ t ∈ S.A, g t = t) (q c) : spare g • comb K (ev <| S.E q ·) c = comb K (ev <| S.E q ·) (spare g • c ·) := by
    simp only [comb_eq, Finset.smul_sum, smul_mul', spare_ev, smul_emb, (S.lies_E ..).fixed fix]
  have inv (t) (m : t ∈ S.A) : g⁻¹ t = t := Equiv.Perm.inv_eq_iff_eq.2 (fix t m).symm
  replace e (q) : g • X q = X q := congrFun e q
  refine ⟨null_mono h.null (by simp), fun q a b => ?_, fun q k => ?_, fun {c d} a b eq => ?_⟩
  · simpa only [smul_mul', (S.lies_V ..).fixed fix] using! congrArg (g • ·) (h.deg q a b)
  · simpa only [MulSemiringAction.toRingHom_apply, smul_sub, smul_mul', e, comb_eq, Finset.smul_sum, smul_emb, (S.lies_E ..).fixed fix] using!
      map_dvd (MulSemiringAction.toRingHom 𝔖 F g) (h.dvd q k)
  have has {c} (a : S.Has v c) : S.Has v (spare g⁻¹ • c · ·) := fun q l => by rw [← cut inv, ← smul_mul', a]
  obtain ⟨w, k⟩ := h.span (has a) (has b) <| (smul_vec ..).trans <| by
    simpa only [smul_mul', spare_ev, out inv, inv_smul_eq_iff.2 (e _).symm] using! vec_spare g⁻¹ ((smul_vec ..).symm.trans eq)
  have back (x : K) : spare g • spare g⁻¹ • x = x := by simp
  exact ⟨(spare g • w · ·), by simpa only [out fix, back, Finset.smul_sum, smul_mul', spare_ev, (lies_range_odd_oddEmbedding _).fixed (g := spare g) (by simp)] using! vec_spare g k⟩

namespace Exchange
variable [Serves K F] (S : Exchange K F)

theorem exists_mirror {J : Site ↪ Site} (d : .range J ⊆ S.Bᶜ) (o : Lies S.Bᶜ x) (v) : ∃ q p, S.IsPoly v q ∧ S.IsPoly v p ∧
    (∀ ⦃w a⦄, a ∈ S.O w → S.Θ (p • a) = x • S.Θ (q • a)) ∧ Rk (S.O v ⊓ (S.O v).comap (times K x)) ⊥ ≤ .ofReal (‖q‖ * area v) := by
  obtain ⟨X, on, rfl⟩ := exists_rep d o
  replace o := on
  obtain ⟨u, Z, h, far⟩ : ∃ u Z, S.Spans v X u Z ∧ Lies S.Bᶜ (u, fun p : Σ q, (Fin 2 × Fin (S.n q)) × Fin 2 × Fin (S.n q) => Z p.1 p.2.1 p.2.2) := by
    obtain ⟨⟨u, Z, h⟩, T, sub, count, o⟩ := And.intro (S.exists_spans v X) o.exists_countable
    obtain ⟨g, fix, l⟩ := Free.exists_into (count.union S.countable) (Nominal.lies (u, fun p : Σ q, (Fin 2 × Fin (S.n q)) × Fin 2 × Fin (S.n q) => Z p.1 p.2.1 p.2.2)) J
    exact ⟨_, _, h.copy (fix · <| .inr ·) (o.fixed (fix · <| .inl ·)), l.mono (Set.union_subset (Set.inter_subset_left.trans (Set.union_subset sub S.disjoint.subset_compl_right)) d)⟩
  rw [lies_prod] at far
  have val (q w p) : Mx.lin (.of fun a b => ev (Z q a b) * od (corner K (S.κ q))) w p = ∑ k, ev (Z q p k) * (od (corner K (S.κ q)) * w k) := by simp [mulVec, dotProduct, mul_assoc]
  obtain ⟨z, poly, big, small⟩ := S.exists_matrix (v := v) (fun q => .of fun a b => ev (Z q a b) * od (corner K (S.κ q)))
    (fun q a b => (lying K _).mul_mem ((lies_move _ (far.2.apply ⟨q, a, b⟩)).mono (Set.image_compl_subset TestsBoundedBy.even.injective))
      ((lies_range_odd_oddEmbedding _).mono (disjoint_halves.mono_left (Set.image_subset_range ..)).subset_compl_left))
    fun q a b => by rw [of_apply, Pads.cut, (evenEmbedding_apart_oddEmbedding ..).commute.symm.mul_mul_mul_comm, ← map_mul, ← map_mul, h.deg, corner_spec.1]
  have mirror {w a} (m : a ∈ S.O w) (b) : S.Θ (z 1 b • a) = mk₃ X • S.Θ (z 0 b • a) := by
    obtain ⟨d, col, k⟩ := small b (S.O_le _ m)
    rw [(k 0).2, (k 1).2]
    refine .symm ((smul_vec ..).trans (vec_eq_vec (vec_share h.null fun q => ?_)))
    have comm {y : F} (o : Lies S.Bᶜ y) (j l) := (Apart.commute ⟨_, S.lies_E' q j l, o⟩).map ev
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ => Finset.dvd_sum fun l _ => ?_
    obtain ⟨w, e⟩ := col q j l
    replace e (i) : d i q j l = _ := funext fun a => (congrFun e (i, a)).symm.trans (val ..)
    obtain ⟨t, k⟩ := Finset.dvd_sum (s := .univ) fun k _ => (map_dvd ev (h.dvd q k)).mul_right (emb K F (od (corner K (S.κ q)) * w k))
    refine ⟨ev (S.E' q j l) * t, ?_⟩
    rw [← (comm (far.1.apply q) ..).left_comm, ← k, e, e, comb_mulVec, comb_mulVec, ← (comm (o.apply q) ..).left_comm, ← mul_sub,
      Finset.mul_sum _ _ (ev (X q)), ← Finset.sum_sub_distrib]
    simp only [map_sub, sub_mul, map_mul ev, mul_assoc]
  obtain ⟨w, t, same⟩ := exists_sample (Up K) (z.submatrix (fun _ : Unit => 0) id)
  obtain ⟨g, fix, off⟩ := (lies_pi.2 (poly 0 · |>.2)).exists_copy S.countable (Nominal.lies fun b => rep (w b ()))
  obtain ⟨c, const, dvd⟩ : ∃ c : Fin 2 → Up F, (∀ b, S.IsPoly 0 (c b)) ∧ ∀ b, z 0 0 * c 0 + z 0 1 * c 1 ∣ z 0 b :=
    ⟨fun b => g • emb _ (Up F) (w b ()), fun b => by beta_reduce; rw [smul_emb, ← mk_rep (w ..), smul_mk₃]; exact S.isPoly_const (off.apply b).apply, fun b => ⟨g • t () b, by
      simpa [mul_apply, show ∀ b, g • z 0 b = z 0 b from congrFun fix] using congrArg (g • · () b) same.symm⟩⟩
  have each (a b) : S.IsPoly v (z a b * c b) := by simpa using (poly a b).1.mul (const b)
  refine ⟨_, _, (each 0 0).add (each 0 1), (each 1 0).add (each 1 1), fun w a m => ?_, ?_⟩
  · rw [add_smul, add_smul, S.Θ_add ((each ..).mem m) ((each ..).mem m), S.Θ_add ((each ..).mem m) ((each ..).mem m), smul_add]
    simp only [mul_smul, mirror ((const _).mem m)]
  refine (S.Rk_le (Y := S.O v ⊓ (times K _).range) inf_le_left fun a m => ⟨S.Θ_mem m.1, ?_⟩).trans (S.even (inf_le_left.trans (S.O_le v)) fun _ => And.right)
  obtain ⟨⟨c, a, rfl⟩, d, b, e⟩ := And.intro (S.O_le _ m.1) (S.O_le _ m.2)
  obtain ⟨w, e⟩ := h.span a b e.symm
  obtain ⟨t, k⟩ := big (fun i q l => ∑ k, ev (Z q (i, l) k) * (od (corner K (S.κ q)) * w q k)) fun q => ⟨w q, funext (val q _)⟩
  rw [← e, ← k 0]
  exact Submodule.sum_mem _ fun b _ => let ⟨y, e⟩ := dvd b; ⟨y • t b, (mul_smul ..).symm.trans (congrArg (· • _) e.symm)⟩

omit [Serves K F] in
variable {S} in
theorem Agrees.norm_le (h : S.Agrees ε x y) {z q p : Up F} {D : ℝ} (a : S.IsPoly (D, D) q) (b : S.IsPoly (D, D) p) (e : ∀ ⦃w a⦄, a ∈ S.O w → S.Θ (p • a) = z • S.Θ (q • a)) :
    ‖y * q - p‖ ≤ ε + ‖x - z‖ := by
  have t := ((((tendsto_const_nhds (x := D)).div_atTop tendsto_id).const_sub 1).pow 2).const_mul ‖y * q - p‖
  rw [sub_zero, one_pow, mul_one] at t
  refine le_of_tendsto t ?_
  filter_upwards [h.2, eventually_gt_atTop 0, eventually_ge_atTop D] with n l pos big
  have mem {q w} (a : S.IsPoly (D, D) q) (m : w ∈ S.O (n - D, n - D)) : q • w ∈ S.O (n, n) := by simpa using a.mem m
  let W := S.O (n - D, n - D) ⊓ (S.mirror (n, n) (S.agree x y (n, n))).comap (times K q)
  have one : Rk (S.O (n - D, n - D)) W ≤ _ := (Rk.self_inf ..).trans_le <| (Rk.mono_left (X' := (S.mirror (n, n) ⊤).comap (times K q)) fun _ m => ⟨mem a m, trivial⟩).trans <|
    (Rk.comap_le ..).trans ((S.Rk_mirror ..).trans_le ((Rk.mono_left inf_le_left).trans l))
  have val {w} (m : w ∈ W) : (y * q - p) • w ∈ S.O (n, n) ∧ (x - z) • S.Θ (q • w) = S.Θ ((y * q - p) • w) := by
    obtain ⟨m, -, -, i, k⟩ := m
    rw [DistribSMul.toLinearMap_apply] at i k; rw [S.Θ_Θ (mem a m)] at k
    rw [sub_smul, mul_smul, ← k, S.Θ_sub (S.Θ_mem i) (mem b m), S.Θ_Θ i, e m, sub_smul]; exact ⟨sub_mem (S.Θ_mem i) (mem b m), rfl⟩
  have two := (S.Rk_le (X := W.map (times K (y * q - p))) (Y := S.O (n, n) ⊓ (times K (x - z)).range) (by rintro _ ⟨w, m, rfl⟩; exact (val m).1)
    (by rintro _ ⟨w, m, rfl⟩; exact ⟨S.Θ_mem (val m).1, _, (val m).2⟩)).trans (S.even (inf_le_left.trans (S.O_le _)) fun _ => And.right)
  rw [Rk.map_bot] at two
  have A := area_nonneg (n, n); have := h.1
  have k := (S.norm_le ..).trans ((Rk.triangle _ W _).trans (add_le_ofReal one two))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), area_diag pos.le, area_diag (sub_nonneg.2 big)] at k
  dsimp; field_simp; linarith

end FormsAsCovers.Summit.Prime.Yoneda.Exchange
