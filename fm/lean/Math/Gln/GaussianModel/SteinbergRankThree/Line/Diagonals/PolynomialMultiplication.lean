import Gln.GaussianModel.SteinbergRankThree.Line.Diagonals.CurveStructure
import Gln.GaussianModel.MaassForms.Line.Values.Defs

namespace SteinbergRankThree.Line.Diagonals
open GaussianFoundations Maass Maass.Line.Diagonals Adic Filter Topology Polynomial SteinbergRankThree.Line.Embedding
variable {K : Type} [Field K] [NumberField K] {v : Ideles.Place K} {σ : Scale} {r : σ → ℤ} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {F : Embedding v E}
  {k : Lin} [Tensor k] [Complete k] {𝒜 : Adic σ E k} {T T' V : Frame k (Shift v) (Away v)} {A B : Div v} {α : Profile (Shift v)}

theorem eventually_eqn_dvd (g) (A B : Div v) {δ : ℝ} (p : 0 < δ) : ∀ᶠ i in σ.𝒰, eqn r F g ((A + B).lower δ) i ∣ eqn r F g A i * eqn r F g B i := by
  filter_upwards [(σ.tendsto_cast.const_mul_atTop p).eventually_ge_atTop 2] with i l
  simp only [eqn, ← F.zeros_add, F.zeros_dvd_zeros]; intro a
  simp only [Finsupp.add_apply, orders_apply, Divisor.translate_apply, Divisor.lower_apply, Divisor.add_apply, max_eq_left p.le]
  generalize (g i)⁻¹ • addr v a = x
  split; swap; rfl
  apply Nat.floor_le_of_le
  rw [max_mul_of_nonneg _ _ (by simp), zero_mul, Nat.cast_add]
  exact max_le (by linarith [Nat.lt_floor_add_one (A x * σ.N i), Nat.lt_floor_add_one (B x * σ.N i)]) (by positivity)

theorem inf_D_eq_bot (d : Disjoint T.sites T'.sites) (s : V.sites = T.sites) (e : ∀ A, V.K A = V.K 0 ⊓ T.K A) (w : V.width ≤ α.mass) :
    V.K 0 ⊓ T'.K 0 ⊓ T.D T' α = ⊥ := by
  have d' := s ▸ d
  refine le_bot_iff.1 ((le_inf ?_ (inf_le_left.trans inf_le_left)).trans (Frame.D_inf_K (ψ := α.star) (E := 0) d'.symm (by simpa)).le)
  rw [Frame.D_symm, Frame.le_D]; intro A B b
  have p (Q : k.Sub Unit) : Q.pow Unit = Q := by ext x; simp [Unique.forall_iff]
  have := inf_sup_pow (Frames.indep_K d' 0 B) (Frames.indep_K d A B)
  rw [p] at this
  grw [T.D_le_box T' b, T.box_eq T' d, V.box_eq T' d', e A, this]; order

theorem Pair.taylor (P : Pair r F 𝒜 T T') (h : Margin α A B) (i) (H : E[X]) {e : ℕ} (l : e + P.d i ≤ P.d' i) :
    multiples (eqn r F P.g B i) (P.d i) ⊠ multiples H e ≤
      degreeLT E (min (P.d i) (P.lines 1 α i).natDegree) ⊠ multiples (eqn r F P.g' A i * H) (P.d' i) ⊔
        P.diag (fun i => aeval (ζ E - (1 : F.Circle).mult • ζ' E) (P.lines 1 α i)) i := by
  refine tens_le.2 fun g a q b => ?_
  obtain rfl | z := eq_or_ne g 0
  · simp
  have n := (natDegree_lt_iff_degree_lt z).2 (mem_multiples.1 a).1
  obtain ⟨p, m, v⟩ := (axes E).divide_form (M := .comap (.mulRight E (aeval (ζ' E) q))
      (degreeLT E (min (P.d i) (P.lines 1 α i).natDegree) ⊠ multiples (eqn r F P.g' A i * H) (P.d' i))) _ monic_eqn monic_eqn
    (aeval_mem_total left_mem_total g) (Ideal.mem_of_dvd _ (_root_.map_dvd _ (mem_multiples.1 a).2) (P.margin h i)) fun u v s t w => by
      rw [Submodule.mem_comap, LinearMap.mulRight_apply, mul_assoc, ← map_mul]
      exact total_mul_aeval_mem (aeval_mem_total (form_mem_total _) u)
        (mem_multiples.2 ⟨(mem_multiples.1 (mul_mem_multiples le_rfl b)).1, mul_dvd_mul t (mem_multiples.1 b).2⟩) (lt_min (by omega) s) (by omega)
  refine Submodule.mem_sup.2 ⟨_, m, _, P.mem_diag.2 ⟨?_, v.mul_right (aeval (ζ' E) q)⟩, by simp [sub_mul]⟩
  rw [sub_mul, P.rect_zero]
  exact sub_mem (mem_tens a.1 (degreeLT_mono (by omega) b.1)) (tens_mono (degreeLT_mono (min_le_left ..)) inf_le_left m)

theorem multiplies {C : Curve k (Shift v) (Away v)} (h : IsLevel v σ r) (c : ∀ T, AtLevel F 𝒜 r T → T ∈ C.frames) : Maass.Line.Multiplies C := by
  intro α D D' R p l s
  obtain ⟨B, u, t, o⟩ := exists_tower F 𝒜 h D s
  obtain ⟨B', u', t', o'⟩ := exists_tower F 𝒜 h D' (s.union B.chart.sites.countable_toSet)
  rw [Set.disjoint_union_left] at o'
  obtain ⟨d, m⟩ := HasMass.exists v h.tendsto p.le
  obtain ⟨e, n⟩ := HasMass.exists v h.tendsto (sub_pos.2 l).le
  obtain ⟨T, a, w, -⟩ := t.frame 1 m le_rfl
  obtain ⟨T', a', w', rfl⟩ := t'.frame 1 (sub_add_cancel D' D ▸ n.add m : HasMass v r _ D') le_rfl
  obtain ⟨X, x, wx, ux⟩ := t'.frame 1 n (by linarith)
  let P : Pair r F 𝒜 T T' := ⟨a, a', a.sites ▸ a'.sites ▸ o'.2, h.tendsto, by linarith, by linarith⟩
  have cut := P.cuts_lines 1 α
  obtain ⟨V, v, wv, -⟩ := t.frame 1 (m.min cut.mass) (min_le_left ..)
  have sv := v.sites.trans a.sites.symm
  have z := inf_D_eq_bot (α := α) P.disjoint sv (t.inf v a (by simp)) (by simp [wv])
  refine ⟨T, c _ a.atLevel, T', c _ a'.atLevel, X, V.K 0, w, w', wx, a.sites ▸ o.symm, a'.sites ▸ o'.1.symm, P.disjoint, x.sites.trans a'.sites.symm, ux,
    t'.inf x a' (by simp), sv ▸ V.on_K 0, z, fun A A' S g => ?_⟩
  refine ge_of_tendsto (((tendsto_const_nhds.inf_nhds (T'.tendsto_K_lower _)).sup_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := .Ioi 0) fun δ (p : 0 < δ) => ?_)
  have y : P.red _ = B.red 𝒜 _ ⊓ B'.red 𝒜 _ := P.red_tens (Y := fun i => multiples (eqn r F 1 0 i) (min (d i) (P.lines 1 α i).natDegree))
    (Y' := fun i => multiples (eqn r F 1 ((A + A').lower δ) i) (e i + d i))
    (.of_forall fun _ => inf_le_left.trans (degreeLT_mono (min_le_left ..))) (.of_forall fun _ => inf_le_left)
  replace y := y.trans (congrArg₂ _ (v.K_eq _) (a'.K_eq _)).symm
  rw [← F.lift_D, ← cut.red_diag] at z ⊢
  rw [← y, ← P.red_sup (M' := P.diag _) (fun i => tens_mono (multiples_mono dvd_rfl (min_le_left ..)) (multiples_mono (eqn_dvd bot_le) le_rfl))
    (fun _ => inf_le_left) (by grw [y, T'.K_le, z]; exact bot_le), a.K_eq, x.K_eq]
  refine (P.red_tens (.of_forall fun _ => inf_le_left) (.of_forall fun _ => inf_le_left.trans (degreeLT_mono le_self_add))).ge.trans (P.red_mono ?_)
  filter_upwards [eventually_eqn_dvd (r := r) (F := F) 1 A A' p] with i v
  exact (P.taylor g i _ le_rfl).trans (sup_le_sup_right (tens_mono (by rw [eqn_zero, multiples_one]) (multiples_mono v le_rfl)) _)

end SteinbergRankThree.Line.Diagonals
