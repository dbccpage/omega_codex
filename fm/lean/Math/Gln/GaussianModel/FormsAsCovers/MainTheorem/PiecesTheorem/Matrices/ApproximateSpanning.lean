import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.GeneratorMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Main

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over RamanujanBound Matrix
open Free (act Gives)
open Submodule (span)

local notation "I" => ℕ × ℕ × ℕ

variable {K F α : Type} [OpField K] [OpField F] {v : ℝ × ℝ} {ε ω t : ℝ}

theorem exists_spread {e f : K} (i : e * e = e) (j : f * f = f) {r : ℕ} (l : ‖e‖ ≤ r * ‖f‖) : ∃ w w' : Fin r → K, ∑ l, w l * f * w' l = e := by
  obtain ⟨q, idem, -, right, rk⟩ := Mx.exists_part (p := diagonal fun _ : Fin r => f) (by simp [j]) (norm_nonneg e) (by simpa [Mx.rk_diagonal])
  have k : diagonal (fun _ : Unit => e) * diagonal (fun _ => e) = diagonal fun _ => e := by simp [i]
  obtain ⟨a, b, ab, ba, -⟩ := Mx.exists_equivalent k idem (by simp [Mx.rk_diagonal, rk])
  have h : a * q * diagonal (fun _ : Fin r => f) * b = diagonal fun _ => e := by rw [Matrix.mul_assoc a, right, ← ba, ← k, ← ab]; simp only [Matrix.mul_assoc]
  exact ⟨(a * q) (), (b · ()), by simpa only [mul_apply (N := b), mul_diagonal, diagonal_apply_eq] using congrFun₂ h () ()⟩

theorem Pads.le_excess [Consts K F] (S : Pads K F) (a : 0 < area v) (p : 0 < ε) : ∀ᶠ q in tripleUltrafilter, 1 - ε ≤ excess K (S.κ q * area v) (.range (S.pad q v)) ∅ := by
  have z := half_pos (mul_pos p a)
  filter_upwards [S.rich v _ z, (S.size v).eventually_const_le (sub_lt_self _ z)] with q rich size
  have κ : (0 : ℝ) < S.κ q := mod_cast S.pos q
  refine Variety.le_excess fun y r z l => ?_
  have k : Rk (Mx.img (diagonal fun _ : Fin (S.n q) => S.V q v)) ⊥ ≤ _ := (Rk.mono_left (X' := fixed _ (S.V q v)) <| by
    rintro _ ⟨c, rfl⟩ l; simp [mulVec_diagonal, ← mul_assoc, S.nested]).trans <| (Rk.map_add_comap (f := comb K (S.E q)) (Y' := ideal K y) bot_le _).ge.trans <|
      add_le_add (le_trans (Rk.mono (by
        rintro _ ⟨c, m, rfl⟩; exact (Yoneda.range_comb _).le ⟨c, by simp only [comb_eq, pad, mul_assoc, ← map_mul, m _]⟩) (by simp)) l) (rich y)
  rw [Mx.Rk_img, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), Mx.rk_diagonal] at k
  rw [le_div_iff₀ κ] at size
  exact le_of_mul_le_mul_left (by simp at k; linarith) (mul_pos κ a)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {h : Deg H} {M : Y.Mod H}

namespace NearSectionPair
variable {S : Exchange Y.C F} (T : NearSectionPair H S) (L : Flat fun _ => M)

def made (ξ : α → I → M.obj h) (v : ℝ × ℝ) : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj (h + T.deg v)) := span _ {w | ∃ i, ∃ x ∈ S.O v, T.π L (ξ i) _ x = w}

omit [Serves Y.C F] in
theorem exists_π {ξ : I → M.obj h} (g : IsGood S ξ) (p : 0 < t) (C : T.Exact (v - (t, t)) t) (c : S.Coeffs) :
    ∃ x ∈ S.O v, act L _ _ (Y.seq C.σ) (T.π L ξ (h + T.deg v) x) = L.lim (h + T.deg v) fun q => Free.comb (fun l => mul M h _ (C.β q l) (ξ q)) (c q) := by
  have k := gives_comb L ξ (n := S.κ) C.null (fun q i => T.low (C.num q i) (sub_add_cancel ..).le) C.dvd fun q l => od (corner _ (S.κ q)) * c q l
  have same (q) : Free.comb (fun l => mul M h (h + T.deg v) (C.β q l) (ξ q)) (od (corner _ (S.κ q)) * c q ·) = Free.comb (fun l => mul M h _ (C.β q l) (ξ q)) (c q) := by
    simp only [Free.comb_apply]; exact Finset.sum_congr rfl fun l _ => by rw [op_mul, mul_smul, ← LinearMap.map_smul, g.small]
  simp only [same] at k
  obtain ⟨y, e⟩ := (C.narrow.bijective L _).2 (L.lim (h + T.deg v) fun q => Free.comb (fun l => mul M h _ (C.β q l) (ξ q)) (c q))
  refine ⟨S.out fun q l => S.cut q (v - (t, t)) * c q l, S.mem_O.2 ⟨t, p, _, fun q l => by rw [← mul_assoc, S.cut_cut q le_rfl], rfl⟩,
    .trans (congrArg _ (Sends.eq g ⟨_, _, C.narrow, rfl, (congrArg₂ (Gives L S.κ ξ _) (funext fun q => ?_) e.symm).mp k⟩)) e⟩
  simp only [comb_eq, map_sum, map_mul, Finset.mul_sum, Pads.pad, Pads.cut, ← map_ev (emb _ F), T.const, map_ev T.ι, mul_assoc, map_ev (emb _ Y.Fn)]

theorem exists_seeds (big : X.IsBig H) (steady : IsSteady M h) (pos : 0 < t) (thin : Kernels M h (T.deg (t, t)) ω) (p : 0 < ε) :
    ∃ (r : ℕ) (ξ : Fin r → I → M.obj h), (∀ j, IsGood S (ξ j)) ∧ dim M h * (1 - ε - ε) - ω - ε ≤ (Rk (T.made L ξ (t, t)) ⊥).toReal := by
  obtain ⟨C⟩ := T.nonempty_exact ((t, t) - (t / 2, t / 2)) (half_pos pos)
  have A : 0 < area ((t, t) - (t / 2, t / 2)) := by simp only [area, Prod.mk_sub_mk, sub_half]; positivity
  obtain ⟨r, l⟩ := exists_nat_gt (2 * dim M (h + T.deg (t, t)) / (area ((t, t) - (t / 2, t / 2)) * ε))
  have D := dim_nonneg (M := M) (a := h + T.deg (t, t))
  have z : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) l
  have κ (q) : (0 : ℝ) < S.κ q := mod_cast S.pos q
  let n (q) := ⌈(S.κ q / r : ℝ)⌉₊
  let V (q) (ξ : M.obj h) := span Y.Cᵐᵒᵖ (.range fun j => mul M h (h + T.deg (t, t)) (C.β q j) ξ)
  have : ∀ q, Nonempty {ξ : M.obj h // IsOdd M ξ ∧ op (od (corner Y.C (n q))) • ξ = ξ} := fun _ => ⟨0, fun _ => by simp, smul_zero _⟩
  have k : ∀ᶠ q in tripleUltrafilter, ∃ ξ : {ξ : M.obj h // IsOdd M ξ ∧ op (od (corner Y.C (n q))) • ξ = ξ}, dim M h * (1 - ε - ε) - ω - ε ≤ (Rk (V q ξ) ⊥).toReal := by
    have null := ((tendsto_mk₃ (Y.fn <| C.σ ·)).const_sub 1).add (mk₃_eq_zero.1 C.null)
    rw [isUnit_iff_rank.1 C.narrow.2, sub_self, add_zero] at null
    filter_upwards [S.le_excess A (half_pos p), null.eventually_le_const (half_pos p), S.top.eventually_ge_atTop r] with q large small top
    obtain ⟨ξ, o, c, k⟩ := steady.plain.exists_generator (T.isConvex (v := (t, t)) ⟨pos.le, pos.le⟩) (s := C.β q) (by simpa using C.num q) (n := n q) (ρ := ε)
      (Nat.ceil_pos.2 (div_pos (κ q) z)) thin (mul_pos (κ q) A) (by
        have one : (1 : ℝ) ≤ S.κ q / r := (one_le_div z).2 (mod_cast top)
        rw [div_lt_iff₀ (by positivity)] at l
        grw [show (n q : ℝ) ≤ 2 * (S.κ q / r) from (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)]
        have := κ q
        field_simp; linarith) p
    have e := ((Change.same T.ι T.const).excess _ (Set.finite_range (S.pad q _)) _ (mul_pos (κ q) A)).ge.trans
      ((congrArg (excess Y.C _ · ∅) (Set.range_comp ..)).ge.trans (Free.excess_le_of_dvd (C.dvd q) _))
    exact ⟨⟨ξ, o, c⟩, by nlinarith [dim_nonneg (M := M) (a := h)]⟩
  obtain ⟨ξ, k⟩ := Filter.skolem.1 k
  choose w w' e using fun q => exists_spread (r := r) (corner_spec (K := Y.C) (n := n q)).1 (corner_spec (n := S.κ q)).1 <| by
    rw [corner_spec.2, corner_spec.2, ← div_eq_mul_inv, ← inv_div]; exact inv_anti₀ (div_pos (κ q) z) (Nat.le_ceil _)
  let ζ (j q) := op (od (w q j * corner _ (S.κ q))) • (ξ q).1
  have good (j) : IsGood S (ζ j) := ⟨⟨fun q c => by rw [LinearMap.map_smul, (ξ q).2.1, ← mul_smul, ← mul_smul, ← op_mul, ← op_mul, (evenEmbedding_apart_oddEmbedding ..).commute.eq],
    fun q => by rw [← mul_smul, ← op_mul, ← map_mul, mul_assoc, corner_spec.1]⟩, big, steady⟩
  refine ⟨r, ζ, good, ?_⟩
  rw [← Rk.map_eq (C.narrow.bijective L _).1, Submodule.map_bot]
  refine Free.le_Rk_of_lim L (V := fun q => V q (ξ q)) (fun _ => Submodule.fg_span (Set.finite_range _)) (fun x m => ?_) fun _ l => k.mono fun _ => l.le.trans
  choose c m using fun q => (Free.range_comb _).ge (m q)
  have : x = ∑ j, fun q => Free.comb (fun l => mul M h (h + T.deg (t, t)) (C.β q l) (ζ j q)) fun l => od (w' q j) * c q l := funext fun q => by
    simp only [← m, Finset.sum_apply, Free.comb_apply]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    nth_rw 1 [← (ξ q).2.2]
    simp only [ζ, LinearMap.map_smul, ← mul_smul, ← op_mul, ← Finset.sum_smul, ← Finset.op_sum, ← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum, e]
  rw [this, map_sum]
  exact sum_mem fun j _ => let ⟨x, m, e⟩ := T.exists_π L (good j) (half_pos pos) C fun q l => od (w' q j) * c q l; ⟨_, Submodule.subset_span ⟨j, x, m, rfl⟩, e⟩

structure Generates (h : Deg H) : Prop where
  big : X.IsBig H
  steady : IsSteady M h
  thin : ∀ ε > 0, ∀ᶠ t in 𝓝[>] 0, Kernels M h (T.deg (t, t)) ε ∧ dim M (h + T.deg (t, t)) ≤ dim M h + ε
  span : ∃ c > 0, ∀ ⦃s t : ℚ⦄, 0 < s → s < t → t ≤ 2 * s + c → ∃ z : Fin 2 × Fin 2 → Up F, (∀ j, S.IsPoly (t - s, t - s) (z j) ∧ up T.ι (z j) ∈ Y.wideSec (T.deg (t - s, t - s))) ∧
    ⨆ j, (act L (h + T.deg (s, s)) (h + T.deg (t, t)) (up T.ι (z j))).range = ⊤

variable {T L} in
theorem Generates.exists_seeds (g : T.Generates L h) {t : ℚ} (pos : 0 < t) (p : 0 < ε) :
    ∃ (r : ℕ) (ξ : Fin r → I → M.obj h), (∀ j, IsGood S (ξ j)) ∧ ∀ n ≥ t, Rk ⊤ (T.made L ξ (n, n)) ≤ .ofReal (ε * n ^ 2) := by
  obtain ⟨c, z, span⟩ := g.span
  wlog small : t ≤ c / 2 generalizing t
  · exact (this (half_pos z) le_rfl).imp fun _ => .imp fun _ => .imp_right fun h n l => h n (by linarith)
  have D := dim_nonneg (M := M) (a := h)
  obtain ⟨η, k, lt⟩ := exists_pos_mul_lt (show 0 < ε * t ^ 2 by positivity) (4 * (2 * dim M h + 3))
  obtain ⟨u, m, sub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset (show (0 : ℝ) < t from mod_cast pos)).1 (g.thin η k)
  obtain ⟨s, l⟩ := exists_rat_btwn m.1
  obtain ⟨r, ξ, good, large⟩ := T.exists_seeds L g.big g.steady l.1 (sub l).1 k
  have step {s t : ℚ} {b} (p : 0 < s) (l : s < t) (k : t ≤ 2 * s + c) (le : Rk ⊤ (T.made L ξ (s, s)) ≤ .ofReal (b / 4)) : Rk ⊤ (T.made L ξ (t, t)) ≤ .ofReal b := by
    obtain ⟨z, poly, e⟩ := span p l k
    rw [← e]
    refine (Rk.iSup_le_sum _ _).trans ((Finset.sum_le_sum fun j _ => le_trans (le_trans (Rk.mono (Submodule.map_top _).ge ?_) (Rk.map_le ..)) le).trans ?_)
    · refine (Submodule.map_span_le ..).2 ?_
      rintro _ ⟨i, x, m, rfl⟩
      have n : z j • x ∈ S.O (t, t) := by simpa using (poly j).1.mem m
      exact Submodule.subset_span ⟨i, _, n, T.π_act L (good i) (poly j).2 (by simp) m n⟩
    · rw [Finset.sum_const, ← ENNReal.ofReal_nsmul]; exact ENNReal.ofReal_le_ofReal (by simp; linarith)
  have first : Rk ⊤ (T.made L ξ (s, s)) ≤ .ofReal (ε * t ^ 2 / 4) := by
    have e := congrArg ENNReal.toReal (Rk.add_of_le (le_top (a := T.made L ξ (s, s))) bot_le)
    have fin {U V : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj (h + T.deg (s, s)))} : Rk U V ≠ ⊤ := ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top V) (Rk.mono_left le_top)
    rw [ENNReal.toReal_add fin fin] at e
    replace e := e.trans (tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds)
    rw [ENNReal.le_ofReal_iff_toReal_le fin (by positivity)]; linarith [(sub l).2]
  have a : 0 < s := mod_cast l.1
  have b : s < t := mod_cast l.2.trans_le m.2
  refine ⟨r, ξ, good, fun n le => ?_⟩
  obtain ⟨j, lt⟩ := exists_lt_nsmul pos n
  induction j generalizing n with
  | zero => simp at lt; linarith
  | succ j ih =>
  obtain low | high := le_total n (2 * t)
  · exact step a (by linarith) (by linarith) (first.trans (by gcongr))
  · exact step (s := n / 2) (by linarith) (by linarith) (by linarith) ((ih _ (by linarith) (by rw [succ_nsmul] at lt; linarith)).trans_eq (congrArg _ (by push_cast; ring)))

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
