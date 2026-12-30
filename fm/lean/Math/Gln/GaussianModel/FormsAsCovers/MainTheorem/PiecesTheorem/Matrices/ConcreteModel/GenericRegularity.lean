import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.WeakAndSocle
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.GenericThickness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.Pencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.SubmoduleOfSubspace

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over RamanujanBound Matrix NearSectionPair
open Grand.Limit (Divisors)

local notation "I" => ℕ × ℕ × ℕ

section
variable {F Ω P ρ : Type} [OpField F] [OpField Ω] [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) (H : (convex P).Convex) [Fintype ρ] [DecidableEq ρ]

local notation "𝐡" => Tests.Space.polar H

def koszulEntry (U V : Finset (Fin (d + 1))) : Y.Ring := ∑ i ∈ U with U.erase i = V, Koszul.sign i U • Y.all.value ((Y.all.axes H).x i)

theorem axis_mem (g : Deg H) {U : Finset (Fin (d + 1))} {i} (m : i ∈ U) : (Y.all.axes H).x i ∈ Y.all.deg H (g + U.card • 𝐡 - (g + (U.erase i).card • 𝐡)) := by
  rw [← Finset.card_erase_add_one m, succ_nsmul, ← add_assoc, add_sub_cancel_left]; exact (Y.all.axes H).mem i

theorem koszulEntry_mem (g : Deg H) (U V) : koszulEntry Y H U V ∈ Y.all.sec ↑(g + U.card • 𝐡 - (g + V.card • 𝐡)) := sum_mem fun i k => by
  obtain ⟨m, rfl⟩ := Finset.mem_filter.1 k
  exact zsmul_mem (Y.all.value_mem (axis_mem Y H g m)) _

variable {Y H}

theorem sum_koszulEntry {N : Type} [AddCommGroup N] (g : Deg H) (U) (f : Finset (Fin (d + 1)) → Y.Ring → N)
    (add : ∀ V, ∀ s ∈ Y.all.sec ↑(g + U.card • 𝐡 - (g + V.card • 𝐡)), ∀ t ∈ Y.all.sec ↑(g + U.card • 𝐡 - (g + V.card • 𝐡)), f V (s + t) = f V s + f V t) :
    ∑ V, f V (koszulEntry Y H U V) = ∑ i ∈ U, Koszul.sign i U • f (U.erase i) (Y.all.value ((Y.all.axes H).x i)) := by
  rw [← U.sum_fiberwise U.erase]
  refine Finset.sum_congr rfl fun V _ => ?_
  have k := map_sum (AddMonoidHom.mk' (fun s : Y.all.sec ↑(g + U.card • 𝐡 - (g + V.card • 𝐡)) => f V s) fun s t => add V s s.2 t t.2) (fun i : U.filter (U.erase · = V) =>
    Koszul.sign i.1 U • ⟨_, (Finset.mem_filter.1 i.2).2 ▸ Y.all.value_mem (axis_mem Y H g (Finset.mem_filter.1 i.2).1)⟩) .univ
  rw [koszulEntry, ← Finset.sum_coe_sort, ← Finset.sum_coe_sort (U.filter _)]
  exact .trans (congrArg (f V) (by simp)) (k.trans (Finset.sum_congr rfl fun i _ => (map_zsmul ..).trans (congrArg (_ • f · _) (Finset.mem_filter.1 i.2).2.symm)))

theorem smul_axis (γ : 𝔖) (i) : γ • Y.all.value ((Y.all.axes H).x i) = Y.all.value ((Y.all.axes H).x i) := by
  obtain ⟨x, _, m, e⟩ := (Y.all.exists_params (g' := 𝐡) H.2).choose_spec.2.1
  rw [show (Y.all.axes H).x i = _ from e i, Y.all.value_of (m i), smul_center]

theorem koszul_ker_eq_range {M : Y.Mod H} (L : Flat fun _ => M) (reg : IsRegular M) (fin : ∀ a, elen (M.obj a) ≠ ⊤) {g : Deg H} (c : Grand.Limit.IsConvex g.1) {G} (e : (fun U : Finset (Fin (d + 1)) => g + U.card • 𝐡) = G) :
    (koszul (Y.all.axes H) L.old G).ker = (koszul (Y.all.axes H) L.old G).range := e ▸ (isExactAt_of_good (M := L.old) (𝔸 := Y.all.axes H) H.2
  (fun _ => good_of_fault (M := L.old) fun g c => (tendsto_nhds_unique (L.tendsto_fault g) tendsto_const_nhds).trans ((isExactAt_of_good (𝔸 := Y.all.axes H) H.2 reg c).fault fin)) c).linearMap_ker_eq

theorem act_original {M : Y.Mod H} (L : Flat fun _ => M) {a b : Deg H} {s} (m : s ∈ Y.all.deg H (b - a)) (x) : L.old.act a b s x = Free.act L a b (Y.steady (Y.all.value s)) x := by
  obtain ⟨s, k, rfl⟩ := Y.all.exists_of m
  rw [Y.all.value_of k]
  exact congr(($((Y.constantSectionMap H).res_act L.wide k)).hom x)

namespace Sites
variable [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {B : Ground} {A : B.Tame tripleUltrafilter} {o : Deg H} {N : Sites T A} {φ : F →ₒ Ω}
  (W : Plane S φ T.reserved) {k : Deg H → ℕ} (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (k a)) (clears : T.Clears)

theorem exact_conj {K E α : Type} [OpField K] [OpField E] [Fintype α] [DecidableEq α] (φ : K →+* E) (ψ : Ω →+* E) {p q : Matrix α α K} {p' q' : Matrix α α Ω} {u v : Matrix α α E} (inv : v * u = p.map φ) (pq : p * q = q) (qp : q * p = q)
    (a : p'.map ψ = u * p.map φ * v) (b : q'.map ψ = u * q.map φ * v) (h : Mx.img p ⊓ (Mx.lin q).ker ≤ Mx.img q) : Mx.img p' ⊓ (Mx.lin q').ker ≤ Mx.img q' := by
  obtain ⟨⟨x, ex, -⟩, ⟨y, ey, -⟩, z, ez, -⟩ := And.intro (Mx.regular q) (And.intro (Mx.regular (q * p)) (Mx.regular q'))
  have split : q * x * (p - p * y * (q * p)) = p - p * y * (q * p) := ext_iff_mulVec.2 fun w => by
    obtain ⟨t, e⟩ := h (x := (p - p * y * (q * p)) *ᵥ w) ⟨⟨(1 - y * (q * p)) *ᵥ w, (mulVec_mulVec ..).trans (by rw [mul_one_sub, mul_assoc])⟩,
      (mulVec_mulVec ..).trans (by rw [mul_sub, ← mul_assoc, ← mul_assoc q, ey, sub_self, zero_mulVec])⟩
    rw [← mulVec_mulVec, ← e]; exact (mulVec_mulVec ..).trans (congrArg (· *ᵥ t) ex)
  have l (m) : p.map φ * (q.map φ * m) = q.map φ * (m : Matrix α α E) := by rw [← mul_assoc, ← Matrix.map_mul, pq]
  have r (m) : q.map φ * (p.map φ * m) = q.map φ * (m : Matrix α α E) := by rw [← mul_assoc, ← Matrix.map_mul, qp]
  obtain ⟨s, t, e⟩ : ∃ s t : Matrix α α E, p'.map ψ = q'.map ψ * s + t * (q'.map ψ * p'.map ψ) := ⟨u * (x * (p - p * y * (q * p))).map φ * v, u * (p * y).map φ * v, by
    nth_rw 1 [a, ← eq_sub_iff_add_eq.1 split]
    simp only [a, b, Matrix.map_add φ φ.map_add, Matrix.map_mul, mul_add, add_mul, mul_assoc, ← mul_assoc v, inv, l, r]⟩
  rintro _ ⟨⟨w, rfl⟩, (null : q' *ᵥ p' *ᵥ w = 0)⟩
  have map (m : Matrix α α Ω) (w) : ψ ∘ (m *ᵥ w) = m.map ψ *ᵥ ψ ∘ w := funext (ψ.map_mulVec m w)
  replace e : ψ ∘ (p' *ᵥ w) = q'.map ψ *ᵥ s *ᵥ ψ ∘ w := by rw [map, e]; simp only [add_mulVec, ← mulVec_mulVec, ← map, null]; simp [Function.comp_def, ← Pi.zero_def]
  refine ⟨z *ᵥ p' *ᵥ w, (AddMonoidHomClass.isometry_of_norm _ (norm_hom ψ)).injective.comp_left (show ψ ∘ (q' *ᵥ _) = ψ ∘ (p' *ᵥ w) from ?_)⟩
  rw [map, map z, e, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, ez]

theorem pushMat_one {a : ρ → Deg H} {k : ρ → ℕ} {𝒪} (Q : ∀ r, T.Frame L 𝒪 (a r) (k r)) (f) : pushMat Q Q f * blockDiagonal' (Q · |>.one) = pushMat Q Q f := Matrix.ext fun r c => by
  simpa [pushMat, ← Pi.one_def, mat_one] using blocks_conj (fun _ => 1) (Q · |>.one) (fun r c => NearSectionPair.mat (Q c) (Q r) (f r c)) r c

theorem exact_blocks {deg : ρ → Deg H} (row : ∀ r, Grand.Limit.IsConvex (deg r).1) (s : Prime.blocks Y deg) (h : Mx.img (blockDiagonal' fun r => (R _ (row r)).one) ⊓
    (Mx.lin (secMat (fun r => (R _ (row r)).1) s)).ker ≤ Mx.img (secMat (fun r => (R _ (row r)).1) s)) {v : ∀ r, Fin (k (deg r)) → Op A.L} (mem : ∀ r, v r ∈ Mx.img ((inner R).act (deg r) (deg r) 1))
    (null : ∀ r, ∑ c, (inner R).act (deg c) (deg r) (s.1 r c) *ᵥ v c = 0) :
    ∃ w : ∀ r, _, (∀ r, w r ∈ Mx.img ((inner R).act (deg r) (deg r) 1)) ∧ ∀ r, ∑ c, (inner R).act (deg c) (deg r) (s.1 r c) *ᵥ w c = v r := by
  have val (s : Matrix ρ ρ _) (x r i) : ((inner R).block deg s *ᵥ x) ⟨r, i⟩ = (∑ c, (inner R).act (deg c) (deg r) (s r c) *ᵥ (x ⟨c, ·⟩)) i := by
    rw [Finset.sum_apply]; exact Fintype.sum_sigma _
  choose x eq using mem
  have free (r c) := Joins.isFree ⟨row c, row r, s.2 r c⟩ T o
  obtain ⟨w, e⟩ := exact_conj N.Φ A.ι.toRingHom (diag_inv (R := R) row) (by rw [secMat_one, secMat_eq _ free, one_pushMat]) (by rw [secMat_one, secMat_eq _ free, pushMat_one])
    (ι_block (R := R) row 1) (ι_block row s) (by rwa [secMat_one]) (x := Sigma.uncurry v)
    ⟨⟨Sigma.uncurry x, funext fun ⟨r, i⟩ => (val 1 ..).trans (congrFun ((Fintype.sum_eq_single r fun c n => by
      rw [one_apply_ne' n, (inner R).null (s := 0) ⟨row c, row r, fun _ => zero_mem _⟩ Y.seq.map_zero]; exact zero_mulVec _).trans (by rw [one_apply_eq]; exact eq r)) i)⟩,
      funext fun ⟨r, i⟩ => (val ..).trans (congrFun (null r) i)⟩
  refine ⟨_, fun r => ⟨(w ⟨r, ·⟩), rfl⟩, fun r => .trans (Finset.sum_congr rfl fun c _ => ?_) (funext fun i => (val s w r i).symm.trans (congrFun e _))⟩
  exact (mulVec_mulVec ..).trans (by rw [(inner R).mul (.one (row c)) ⟨row c, row r, s.2 r c⟩, _root_.mul_one]; rfl)

theorem exists_cover {a : ρ → Deg H} {k : ρ → ℕ} {𝒪 n} (Q : ∀ r, T.Frame L 𝒪 (a r) (k r)) (e : ∀ r, Fin n → T.Letter M (a r)) :
    ∃ 𝒵, W.Matches Q 𝒵 (Mx.img (W.lift (blockDiagonal' fun r => mx (Q r).G (e r)))) := by
  rw [Plane.lift, blockDiagonal'_map _ _ (map_zero (up W.j))]
  obtain ⟨p, eq⟩ : ∃ p : W.Vectors M a, Mx.img (p.val Q) = Mx.img (blockDiagonal' fun r => W.lift (mx (Q r).G (e r))) := by
    refine ⟨⟨Fin n, Σ _ : ρ, Fin n, e, 1, fun r c => by rw [one_apply]; split; exacts [W.ring.one_mem, W.ring.zero_mem]⟩, congrArg Mx.img (.trans ?_ (Matrix.mul_one _))⟩
    ext ⟨r, i⟩ c; exact (blockDiagonal'_mulVec (fun r => W.lift (mx (Q r).G (e r))) ((1 : Matrix (Σ _ : ρ, Fin n) _ (Up W.E)) · c) r i).symm
  obtain ⟨u, z, m⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun r => eventually_all.2 (p.mem r))).exists
  rw [← eq]; exact ⟨_, p.matches Q z m⟩

include W clears

set_option maxHeartbeats 800000 in
theorem exact_pushMat {a : ρ → Deg H} {k : ρ → ℕ} {𝒪} (Q : ∀ r, T.Frame L 𝒪 (a r) (k r)) (gen : ∀ r, T.Generates L (a r)) {f} (h : ∀ v ≥ 0, (push L (a := a) f v).ker = (push L f v).range) :
    Mx.img (blockDiagonal' (Q · |>.one)) ⊓ (Mx.lin (pushMat Q Q f)).ker ≤ Mx.img (pushMat Q Q f) := by
  have fix := pushMat_one Q f
  have key (ε) (pos : 0 < ε) : Mx.rk (pushMat Q Q f * pushMat Q Q f) ≤ ε ∧ Mx.rk (blockDiagonal' (Q · |>.one)) ≤ 2 * Mx.rk (pushMat Q Q f) + 2 * ε := by
    obtain ⟨η, z, small⟩ := exists_pos_mul_lt pos (Fintype.card ρ)
    have all (r : ρ) : ∀ᶠ n in atTop, ∃ e : Fin n → T.Letter M (a r), Mx.rk (Q r).one ≤ Mx.rk (mx (Q r).G e) + η := by
      obtain ⟨n, e, -, -, frac⟩ := (Q r).narrow one_pos z
      refine (eventually_ge_atTop n).mono fun _ le => ?_
      obtain ⟨l, rfl⟩ := exists_add_of_le le
      have o : T.Letter M (a r) := T.plain (ξ := 0) ⟨⟨fun _ _ => by simp, by simp⟩, (gen r).big, (gen r).steady⟩
      obtain ⟨E, rfl⟩ : ∃ E : Fin (n + l) → T.Letter M (a r), E ∘ Fin.castAdd l = e := ⟨Fin.append e fun _ => o, funext (Fin.append_left _ _)⟩
      have k : Mx.rk (mx (Q r).G (E ∘ Fin.castAdd l)) ≤ _ := Mx.rk_submatrix_le (mx (Q r).G E) id (Fin.castAdd l)
      exact ⟨E, frac.rk_le.trans (add_le_add k le_rfl)⟩
    obtain ⟨n, e⟩ := (eventually_all.2 all).exists
    choose e large using e
    obtain ⟨𝒵, same⟩ := exists_cover W Q e
    have sub : Mx.img (W.lift (blockDiagonal' fun r => mx (Q r).G (e r))) ≤ Mx.img (W.lift (blockDiagonal' (Q · |>.one))) := by
      have k (r) : (Q r).one * mx (Q r).G (e r) = mx (Q r).G (e r) := Matrix.ext fun i g => congrFun ((Q r).fix (e r g)) i
      rw [← funext k, blockDiagonal'_mul, Plane.lift, Matrix.map_mul, Mx.img_mul]
      exact LinearMap.map_le_range
    replace large : mass (Mx.img (W.lift (blockDiagonal' (Q · |>.one)))) - mass (Mx.img (W.lift (blockDiagonal' fun r => mx (Q r).G (e r)))) ≤ ε := by
      rw [mass_img, mass_img, rk_hom, rk_hom, rk_blocks, rk_blocks, ← Finset.sum_sub_distrib]; exact (Finset.sum_le_card_nsmul _ _ η fun r _ => sub_le_iff_le_add'.2 (large r)).trans (by simpa using small.le)
    generalize Mx.img (W.lift (blockDiagonal' fun r => mx (Q r).G (e r))) = Z at same sub large
    have null := tendsto_nhds_unique_of_eventuallyEq (((same.map Q f).map Q f).tendsto clears) (tendsto_const_nhds (x := 0)) <| (eventually_ge_atTop 0).mono fun v p => by
      simp only [LinearMap.le_ker_iff_map.1 (LinearMap.map_le_range.trans (h _ (add_nonneg p zero_le_one)).ge)]; simp [mass]
    have size := tendsto_finsetSum .univ fun r _ => (gen r).tendsto_dim (Q r)
    simp only [← Finset.sum_div, ← Rk_rows L] at size
    have half := le_of_tendsto_of_tendsto ((tendsto_diag (same.tendsto clears) 1).const_mul 2) (((tendsto_diag ((same.map Q f).tendsto clears) 1).const_mul 2).add size) <| .of_forall fun n => by
      obtain ⟨v, eq⟩ : ∃ v, ((n : ℝ), (n : ℝ)) - 1 = v := ⟨_, rfl⟩
      obtain ⟨x, y⟩ := And.intro (mass_map (push L f (v + 1)) ⊤) (mass_map (push L f (v + 1)) (𝒵 v))
      rw [Submodule.map_top, top_inf_eq, ← h _ (eq_add_of_sub_eq eq ▸ and_self_iff.2 n.cast_nonneg)] at x
      simp only [← mul_div_assoc, ← add_div]; rw [eq, eq_add_of_sub_eq eq]; gcongr
      change _ ≤ _ + mass _; linarith [mass_mono (inf_le_right (a := 𝒵 v) (b := (push L f (v + 1)).ker))]
    refine ⟨?_, by rw [mass_img] at large; simp only [rk_blocks, rk_hom] at large ⊢; linarith [(mass_mono (LinearMap.map_le_range (p := Z))).trans_eq ((mass_img _).trans (rk_hom (up W.j) (pushMat Q Q f)))]⟩
    nth_rw 2 [← fix]; rw [← rk_hom (up W.j), Matrix.map_mul, Matrix.map_mul, ← mass_img, Mx.img_mul, Mx.img_mul]
    exact (Products.relLength_triangle₂ _ _ ⊥).trans ((add_le_add (((Products.relLength_map_le₂ ..).trans (Products.relLength_map_le₂ ..)).trans ((mass_sub sub).ge.trans large)) null.le).trans (add_zero _).le)
  have le : Mx.img (pushMat Q Q f) ≤ Mx.img (blockDiagonal' (Q · |>.one)) ⊓ (Mx.lin (pushMat Q Q f)).ker := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, (mulVec_mulVec x ..).trans (congrArg (· *ᵥ x) (one_pushMat Q f))⟩,
      (mulVec_mulVec ..).trans (by rw [Mx.rk_eq_zero.1 ((le_of_forall_gt_imp_ge_of_dense (key · · |>.1)).antisymm (Mx.rk_nonneg _)), zero_mulVec])⟩
  have sum := mass_map (Mx.lin (pushMat Q Q f)) (Mx.img (blockDiagonal' (Q · |>.one)))
  rw [← Mx.img_mul, fix, mass_img, mass_img] at sum
  have closed := QuaternionForms.saturated_bot.sup_of_field (Submodule.fg_range (Mx.lin (pushMat Q Q f)))
  rw [sup_bot_eq] at closed
  refine closed (((ENNReal.toReal_eq_zero_iff _).1 (ENNReal.toReal_nonneg.antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_))).resolve_right
    (ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top _) (Rk.mono_left le_top)))
  refine (mass_sub le).ge.trans ?_
  rw [mass_img]; linarith [(key _ (half_pos p)).2]

omit W clears in
set_option maxHeartbeats 800000 in
theorem push_koszul (g : Deg H) (w) (free : ∀ U V, T.IsFree (g + V.card • 𝐡 + o) (g + U.card • 𝐡 + o) (QuaternionForms.move T.free fun _ : I => koszulEntry Y H U V)) :
    push L (free · · |>.maps M) w = koszul (Y.all.axes H) L.old fun U => g + U.card • 𝐡 + o + T.deg w := LinearMap.ext fun x => funext fun U => by
  have e (V) : QuaternionForms.move T.free (fun _ : I => koszulEntry Y H U V) = fun _ => koszulEntry Y H U V := (exists_move_eq T.free _).choose_spec.trans <| funext fun _ =>
    Finset.smul_sum.trans (Finset.sum_congr rfl fun i _ => (smul_comm ..).trans (congrArg _ (smul_axis _ i)))
  have sub (V : Finset (Fin (d + 1))) : g + U.card • 𝐡 + o + T.deg w - (g + V.card • 𝐡 + o + T.deg w) = g + U.card • 𝐡 - (g + V.card • 𝐡) := by abel
  have k := sum_koszulEntry (Y := Y) g U (fun V s => Free.act L _ (g + U.card • 𝐡 + o + T.deg w) (Y.steady s) (x V)) fun V s m t n => by
    have k := act_sum L (b := g + U.card • 𝐡 + o + T.deg w) (s := ![Y.steady s, Y.steady t]) (by rw [sub]; exact Fin.forall_fin_two.2 ⟨steady_mem m, steady_mem n⟩) (x V)
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at k; rw [RingHom.map_add]; exact k
  rw [push_apply]
  refine .trans (Finset.sum_congr rfl fun V _ => ?_) (k.trans (.trans (Finset.sum_congr rfl fun i m => ?_) (koszul_apply (𝔸 := Y.all.axes H) (M := L.old) (fun U => g + U.card • 𝐡 + o + T.deg w) x U).symm))
  · exact (Maps.lim_ofSeq L (free U V).1 (free U V).2 (by rw [e, add_sub_add_right_eq_sub]; exact steady_mem (koszulEntry_mem Y H g U V)) _).trans (by rw [e, steady_apply])
  rw [act_original L (by rw [sub]; exact axis_mem Y H g m)]

set_option maxHeartbeats 800000 in
theorem isRegular (reg : IsRegular M) (cv : Grand.Limit.IsConvex o.1) : (inner R).genericCone.IsRegular := fun g c v mem null => by
  have row (U : Finset (Fin (d + 1))) : Grand.Limit.IsConvex (g + U.card • 𝐡).1 := c.add (AddSubmonoid.nsmul_mem (convex P).Convex.toAddSubmonoid H.2 _)
  have joins {U V s} (m : s ∈ Y.all.sec ↑(g + Finset.card U • 𝐡 - (g + Finset.card V • 𝐡))) : Joins (Y := Y) _ _ fun _ => s := ⟨row V, row U, fun _ => m⟩
  have free (U V) := (joins (koszulEntry_mem Y H g U V)).isFree T o
  have key := exact_pushMat W clears (fun U => (R _ (row U)).1.1) (fun U => (R _ (row U)).generates) (f := (free · · |>.maps M)) fun w p => by
    rw [push_koszul g w free]
    exact koszul_ker_eq_range L reg (fun a => ((R _ c).generates.steady.plain.isOver a).finite) ((c.add cv).add (T.isConvex p)) (g := g + o + T.deg w) (G := fun U => g + U.card • 𝐡 + o + T.deg w)
      (funext fun _ => by abel)
  let s : Prime.blocks Y (fun U : Finset (Fin (d + 1)) => g + U.card • 𝐡) := ⟨of fun U V _ => koszulEntry Y H U V, fun U V _ => koszulEntry_mem Y H g U V⟩
  have val (x : ∀ U : Finset (Fin (d + 1)), _) (U) : ∑ V, (inner R).act (g + V.card • 𝐡) (g + U.card • 𝐡) (s.1 U V) *ᵥ x V =
      Near.koszulOf (fun i a b => (inner R).genericCone.act a b (Y.all.value ((Y.all.axes H).x i))) g x U := by
    rw [Near.koszulOf_apply]
    exact sum_koszulEntry g U (fun V s => (inner R).act (g + V.card • 𝐡) (g + U.card • 𝐡) (fun _ => s) *ᵥ x V) fun V _ m _ n =>
      (congrArg (· *ᵥ x V) ((inner R).add (joins m) (joins n))).trans (add_mulVec ..)
  obtain ⟨w, m, e⟩ := exact_blocks R row s (by rw [secMat_eq _ (s := s.1) free]; exact key) mem fun U => (val v U).trans (congrFun null U)
  exact ⟨w, m, funext fun U => (val w U).symm.trans (e U)⟩

end Sites
end

theorem IsBase.isPencil {L : Lin} [World L] [Arith L] {F : Powers.CoverField L} {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Divisors P'] {X : Model P' d'} {Y : X.Over} {K : (convex P').Convex}
    {𝓣 : F.Two} {S} {W : Counted P} {H : Marked F W} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 S} {A : W.Atlas} {pull} {f : A.model.Lower X pull} (h : IsBase H B A) (U : ConstantCompositum (toFn H f Y))
    (Λ : (thin U.change B).Layout) (dom : ∀ v, pull (poles H v) ∈ Deg K) (Z : X.Over) (j) {t : ℚ} (p : 0 < t) : Generic.IsPencil Z ((h.baseComparison₂ U Λ dom).deg (axis j t)) := by
  obtain ⟨n, φ, -, e, -⟩ := h.exists_pencil U Λ j p
  refine ⟨(h.baseComparison₂ U Λ dom).isConvex (by fin_cases j <;> simp [axis, Prod.le_def, p.le]), _, (d' + 1 : ℝ) ^ 2 • (h.baseComparison₂ U Λ dom).deg (axis j t), divides_pencil Z (f.exp n φ) fun x => ?_⟩
  refine .trans (?_ : pull _ x = _) (congrArg _ (congrFun (f.val n φ) x).symm)
  obtain ⟨q, k⟩ | k := f.isPull.apply x <;> simp only [k, e, max_self]

end FormsAsCovers.Summit.Prime.Yoneda
