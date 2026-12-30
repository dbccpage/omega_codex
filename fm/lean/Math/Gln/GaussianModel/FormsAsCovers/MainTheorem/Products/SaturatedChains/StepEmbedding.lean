import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SaturatedChains.ChainHulls
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.Defs

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {g e e' f : Point}
  {I J K : W.Part} {x : F.Axis} {t θ u : ℚ≥0} {μ C L : ℝ} {D : ℚ≥0 → ℝ}

theorem relLength_map_cycles_le {k V U : Type} [OpField k] [AddCommGroup V] [Module kᵐᵒᵖ V] [Module.Finite kᵐᵒᵖ V] [AddCommGroup U] [Module kᵐᵒᵖ U] [Module.Finite kᵐᵒᵖ U]
    {D : V →ₗ[kᵐᵒᵖ] V} {π : V →ₗ[kᵐᵒᵖ] U} {S C : Submodule kᵐᵒᵖ V} {A : Submodule kᵐᵒᵖ U} (sq : ∀ v, D (D v) = 0) (z : ∀ v, π (D v) = 0)
    (s : S ≤ S.comap D) (c : C ≤ C.comap D) (a : C ≤ A.comap π) : xs ((S ⊓ C.comap D).map π) A ≤ xs S C - 2 * xs (S.map D) C := by
  have b : S.map D ≤ S ⊓ C.comap D ⊓ A.comap π := Submodule.map_le_iff_le_comap.2 fun v m => ⟨⟨s m, by simp [sq]⟩, by simp [z]⟩
  have l : S ⊓ C ≤ S ⊓ C.comap D ⊓ A.comap π ⊓ C := fun v m => ⟨⟨⟨m.1, c m.2⟩, a m.2⟩, m.2⟩
  rw [relLength_map_left]
  linarith [relLength_map_left D S C, relLength_eq_sub_inf S (C.comap D), relLength_eq_sub_inf S C, relLength_eq_sub_inf (S ⊓ C.comap D) (A.comap π), relLength_eq_sub_inf (S ⊓ C.comap D ⊓ A.comap π) C, relLength_mono₂ b (le_refl C),
    relLength_mono₂ l (le_refl ⊥)]

namespace Stage

noncomputable def killed (s : Finset (W.Scalar e)) (g : Point) (I J I' : W.Part) : ℝ := exc g (J ⊓ s.inf (·.endo.comap I')) I

theorem excess_inf_comap_le {s : Finset (W.Scalar e)} (h : ∀ z ∈ s, z.endo.map K ≤ I) (g J) : exc g K (s.inf (·.endo.comap J)) ≤ s.card * exc (g + e) I J :=
  (excess_finsetInf_le_sum₂ ..).trans ((s.sum_le_card_nsmul _ _ fun z m => (z.scalar_excess_map_eq_comap ..).ge.trans (excess_mono₂ (h z m) le_rfl _)).trans_eq (nsmul_eq_mul ..))

theorem killed_le (s : Finset (W.Scalar e)) (g) (I J I' A N A' : W.Part) :
    killed s g I J I' ≤ killed s g A N A' + exc g A I + exc g J N + s.card * exc (g + e) I' A' := by
  have := excess_inf_comap_le (s := s) (K := s.inf (·.endo.comap I')) (fun z m => z.endo.gc.l_le (Finset.inf_le m)) g A'
  unfold killed
  generalize s.inf (·.endo.comap I') = a, s.inf (·.endo.comap A') = b at *
  linarith [excess_triangle₃ g (J ⊓ a) (N ⊓ b) I, excess_triangle₃ g (N ⊓ b) A I, excess_inf_inf_le₂ g J a N b]

theorem isMonomial_vertex (x : F.Axis) (θ j) : (W.vertex x θ j).IsMonomial := fun n => ⟨(θ : ℚ) • x.Q.vertex n j, fun p => by
  simpa [F.deg_by, x.eq, map_rat_smul, Rat.smul_def] using mul_le_mul_of_nonneg_left ((x.Q.greatest n p).2 ⟨j, rfl⟩) θ.cast_nonneg,
  Subtype.ext (by simp [vertex, form, Lat.unit, Poly.monomial, Pi.single_apply, apply_ite, ite_smul])⟩

theorem Scalar.IsMonomial.mul {z : W.Scalar e} {y : W.Scalar e'} (h : z.IsMonomial) (k : y.IsMonomial) : (z.mul y).IsMonomial := fun n =>
  let ⟨φ, a, b⟩ := h n; let ⟨ψ, c, f⟩ := k n
  ⟨φ + ψ, fun p => by simpa [F.deg_add] using add_le_add (a p) (c p), by rw [unit_add, b, f]; first | rfl | exact mul_comm ..⟩

theorem exists_killed_mul (s : Finset (W.Scalar e)) (s' : Finset (W.Scalar e')) (h : e + e' = f) (a : ∀ z ∈ s, z.IsMonomial) (b : ∀ z ∈ s', z.IsMonomial) :
    ∃ p : Finset (W.Scalar f), (p.card ≤ s.card * s'.card ∧ ∀ z ∈ p, z.IsMonomial) ∧
    ∀ g I J I' J' K, span e J ≤ J' → killed p g I J K ≤ killed s g I J I' + s.card * killed s' (g + e) I' J' K := by
  classical
  subst h
  refine ⟨.image₂ Scalar.mul s s', ⟨Finset.card_image₂_le .., Finset.forall_mem_image₂.2 fun z m y k => (a z m).mul (b y k)⟩, fun g I J I' J' K l => ?_⟩
  have := excess_inf_comap_le (s := s) (K := J ⊓ (Finset.image₂ Scalar.mul s s').inf (·.endo.comap K)) (I := J' ⊓ s'.inf (·.endo.comap K)) (fun z m =>
    le_inf ((z.endo.gc.monotone_l inf_le_left).trans ((map_le_span z J).trans l)) <| Finset.le_inf fun y k => y.endo.gc.le_u <| (z.map_mul y _).ge.trans <|
      (z.mul y).endo.gc.l_le (inf_le_right.trans (Finset.inf_le (Finset.mem_image₂_of_mem m k)))) g I'
  unfold killed
  generalize (Finset.image₂ Scalar.mul s s').inf (·.endo.comap K) = a, s.inf (·.endo.comap I') = b at *
  linarith [excess_triangle₃ g (J ⊓ a) (J ⊓ b) I, excess_inf_right_le₂ g (J ⊓ a) J b, excess_eq_zero_of_le (inf_le_left (a := J) (b := a)) g]

theorem killed_le_fault {s : Finset (W.Scalar (x.i.by θ))} (h : ∀ i, W.vertex x θ i ∈ s) (g) (A N : W.Sub) :
    killed s g (.principal A) (.principal N) (.principal A) ≤ fault (W.vertex x θ) g A N := by
  let K := s.inf (·.endo.pull A)
  have eq : s.inf (·.endo.comap (.principal A)) = (.principal K : W.Part) := by
    simp only [Endo.comap_principal]; exact (Finset.apply_inf_eq_inf_comp (fun N : W.Sub => (.principal N : W.Part)) principal_inf Order.Ideal.principal_top).symm
  have key n : term (F.deg (g + (∅ : Finset (Fin (x.r + 1))).card • x.i.by θ)) (N ⊓ K) A n ≤ exactnessDefectAt x θ g A N n := by
    rw [exactnessDefectAt_eq, term_eq]
    refine div_le_div_of_nonneg_right ?_ (W.pos n).le
    let a (T : Finset (Fin (x.r + 1))) := F.deg (g + T.card • x.i.by θ) n
    let D := W.koszul x θ n a
    let C (V : W.Sub) := Submodule.pi .univ ((V n).1 <| a ·)
    let π := LinearMap.proj (R := (W.Y n).Cᵐᵒᵖ) (φ := ((W.M n).obj <| a ·)) ∅
    have app v U : D v U = ∑ T, (W.M n).act (a T) (a U) (Koszul.coef (fun j => (W.Y n).all.cen (F.deg (x.i.by θ) n) ((W.vertex x θ j).1 n)) U T).1 (v T) := Summit.Model.block_apply ..
    have inv V : C V ≤ (C V).comap D := fun v m U _ => by rw [app]; exact Submodule.sum_mem _ fun T _ => GradedSubmodules.act_mem _ (m T trivial) _ _
    have one (z : Fin (x.r + 1) → Subring.center ((W.Y n).all.Alg H)) v (m : ∀ i, (W.M n).act (a ∅) (a {i}) (z i) v ∈ (A n).1 _) U :
        Summit.Model.block (W.M n) a a (fun U T => (Koszul.coef z U T).1) (Pi.single ∅ v) U ∈ (A n).1 _ := by
      rw [Summit.Model.block_apply, Fintype.sum_eq_single ∅ (by simp +contextual), Pi.single_eq_same]
      simp only [Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun i k => ?_
      split
      swap; · simp
      obtain rfl : U = {i} := by rw [← Finset.insert_erase k, ‹U.erase i = ∅›]; rfl
      simpa [Koszul.sign] using m i
    have top : ((N ⊓ K) n).1 (a ∅) ≤ (C N ⊓ (C A).comap D).map π := fun v m => ⟨Pi.single ∅ v, ⟨Submodule.le_comap_single_pi ((N n).1 <| a ·) m.1, fun U _ => one _ v (fun i =>
      (((W.vertex x θ i).endo.u n).comap_apply (a := a ∅) (b := a {i}) (by simp [a, F.deg_add]; rfl) _).le
        ((show K ≤ (W.vertex x θ i).endo.pull A from Finset.inf_le (h i)) n _ m.2)) U⟩, by simp [π]⟩
    exact (relLength_mono₂ top le_rfl).trans (relLength_map_cycles_le (fun v => (ker_koszul x θ g n).ge ⟨v, rfl⟩) (fun v => show D v ∅ = 0 by simp [app, Koszul.coef]) (inv N) (inv A)
      fun _ m => m ∅ trivial)
  have lim : Tendsto (exactnessDefectAt x θ g A N) F.𝒰 (𝓝 (fault (W.vertex x θ) g A N)) := tendsto_limUnder_of_abs <|
    ((tendsto_finsetSum .univ fun (T : Finset (Fin (x.r + 1))) _ => tendsto_excess₂ (g + T.card • x.i.by θ) N A).eventually_le_const (lt_add_one _)).mono fun n h => le_trans (by
      rw [abs_of_nonneg ((div_nonneg ENNReal.toReal_nonneg (W.pos n).le).trans (key n))]
      simp only [exactnessDefectAt_eq, term_eq, ← Finset.sum_div, ← relLength_pi₂]
      exact div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg zero_le_two (relLength_nonneg ..))) (W.pos n).le) h
  rw [killed, eq, ← principal_inf]
  simpa only [Finset.card_empty, zero_smul, add_zero] using le_of_tendsto_of_tendsto' (tendsto_excess₂ ..) lim key

end Stage

namespace Family

open Stage

theorem Reg.killed_le (R : 𝒟.Reg x u C D) (fine : 𝒟.IsFine) (a : 𝒟.Def g I) (b : 𝒟.Def g J) (l : I ≤ J) (p : 0 < θ) (le : t + (x.r + 1) * θ ≤ u)
    {s : Finset (W.Scalar (x.i.by θ))} (h : ∀ i, W.vertex x θ i ∈ s) :
    killed s (g + x.i.by t) (𝒟.span (x.i.by t) I) (𝒟.span (x.i.by t) J) (𝒟.span (x.i.by (t + θ)) I) ≤ D θ * ∑ j ∈ .range (x.r + 2), R.irr g (t + j * θ) I J :=
  le_of_forall_mul (2 * D θ + 2 + s.card) fun η q => by
    have near {I} (a : 𝒟.Def g I) : ∃ A, ∀ j ∈ Finset.Iic (x.r + 1), gap (g + x.i.by (t + j * θ)) (.principal A) (𝒟.span (x.i.by (t + j * θ)) I) ≤ η := by
      have lim e : Tends (g + e) (approx g I) (𝒟.span e I) := by simpa using (approx_spec (fine.plain a)).tends_span a fine 0 e
      obtain ⟨k, h⟩ := ((Finset.Iic (x.r + 1)).eventually_all.2 fun (j : ℕ) _ => Tendsto.eventually_le_const q (lim (x.i.by (t + j * θ)))).exists
      exact ⟨_, h⟩
    obtain ⟨A, hA⟩ := near a
    obtain ⟨N, hN⟩ := near b
    simp only [Finset.mem_Iic] at hA hN
    have main := (killed_le_fault h _ A N).trans (R.fault a b l p le fun j m => add_le_add (hA j m) (hN j m))
    have both {g} {I J : W.Part} (h : gap g I J ≤ η) : exc g I J ≤ η ∧ exc g J I ≤ η :=
      ⟨(le_add_of_nonneg_right (excess_nonneg₃ ..)).trans h, (le_add_of_nonneg_left (excess_nonneg₃ ..)).trans h⟩
    have a₀ := (both (hA 0 (by simp))).1
    have a₁ := (both (hA 1 (by simp))).2
    have n₀ := (both (hN 0 (by simp))).2
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at a₀ a₁ n₀
    refine (Stage.killed_le s _ _ _ _ (.principal A) (.principal N) (.principal A)).trans ?_
    rw [add_assoc g, ← Pi.single_add]
    linarith [mul_le_mul_of_nonneg_left a₁ s.card.cast_nonneg]

theorem embeds_one (𝒟 : Family W) (i μ) : 𝒟.Embeds i μ 1 1 := fun g => by
  obtain ⟨z, mono, h⟩ : ∃ z : W.Scalar (i.by (1 - 1)), z.IsMonomial ∧ ∀ I, z.endo.comap I ≤ I := by
    rw [show i.by (1 - 1) = 0 by simp]
    exact ⟨.one W, fun _ => ⟨0, by simp, unit_zero _⟩, fun I => le_trans (b := (Scalar.one W).endo.map ((Scalar.one W).endo.comap I)) (fun N m => ⟨N, m, (Scalar.push_one N).ge⟩) ((Scalar.one W).endo.gc.l_u_le I)⟩
  refine ⟨{z}, ⟨le_rfl, by simpa⟩, fun Y e R y k _ lasts => (Finset.sum_nonpos fun j _ => ?_).trans
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j m => (lasts j (Finset.mem_range.1 m)).nonneg (k j) (y j.le_succ)))⟩
  rw [Finset.inf_singleton]; exact (excess_eq_zero_of_le (inf_le_right.trans (h _)) _).le

theorem Embeds.lower {k m : ℕ} (h : 𝒟.Embeds x.i μ (t + θ) k) (fine : 𝒟.IsFine) (reg : 𝒟.Reg x u C D) (small_chain_kernels : 𝒟.HasSmallChainKernels x.i μ u L) (p : 0 < θ) (one : t + θ ≤ 1)
    (le : t + (x.r + 1) * θ ≤ u) (z : 0 ≤ D θ) (big : D θ * ((x.r + 2) * (|C| * L)) ≤ m) : 𝒟.Embeds x.i μ t (m + (x.r + 1) * k) := fun g => by
  obtain ⟨v, mono, few, all⟩ : ∃ v : Finset (W.Scalar (x.i.by θ)), (∀ z ∈ v, z.IsMonomial) ∧ v.card ≤ x.r + 1 ∧ ∀ i, W.vertex x θ i ∈ v := by
    classical exact ⟨Finset.univ.image (W.vertex x θ), by simp [isMonomial_vertex], Finset.card_image_le.trans (by simp), by simp⟩
  obtain ⟨s, ⟨card, old⟩, key⟩ := h g
  obtain ⟨w, ⟨size, new⟩, mul⟩ := exists_killed_mul (f := x.i.by (1 - t)) v s (by
    rw [← Pi.single_add, tsub_add_eq_tsub_tsub, add_tsub_cancel_of_le (le_tsub_of_add_le_left one)]) mono old
  refine ⟨w, ⟨le_add_left (size.trans (Nat.mul_le_mul few card)), new⟩, fun Y e R y isDef top lasts => ?_⟩
  have e0 : 0 ≤ ∑ j ∈ .range R, e j := Finset.sum_nonneg fun j m => (lasts j (Finset.mem_range.1 m)).nonneg (isDef j) (y j.le_succ)
  have irr i (m : i ∈ Finset.range (x.r + 2)) : ∑ j ∈ .range R, reg.irr g (t + i * θ) (Y j) (Y (j + 1)) ≤ |C| * (L * ∑ j ∈ .range R, e j) := by
    refine (reg.chain R (le.trans' (by gcongr; exact mod_cast Finset.mem_range_succ_iff.1 m)) y isDef).trans (mul_le_mul (le_abs_self C) ?_
      (add_nonneg (Finset.sum_nonneg fun _ _ => kernel_nonneg ..) (kernel_nonneg ..)) (abs_nonneg C))
    exact add_le_of_le_of_nonpos (small_chain_kernels R y isDef top lasts) ((𝒟.kernel_le g _ _ ∅).trans (excess_eq_zero_of_le (le_top.trans top.ge) g).le)
  have step j := mul (g + x.i.by t) (𝒟.span (x.i.by t) (Y j)) (𝒟.span (x.i.by t) (Y (j + 1))) (𝒟.span (x.i.by (t + θ)) (Y j)) (𝒟.span (x.i.by (t + θ)) (Y (j + 1)))
    (𝒟.span (x.i.by 1) (Y j)) ((Stage.span_sup ..).trans_le (sup_le_sup ((Stage.span_span ..).trans_eq (by rw [← Pi.single_add])) (Stage.span_le ..)))
  rw [add_assoc g, ← Pi.single_add] at step
  refine (Finset.sum_le_sum fun j _ => (step j).trans (add_le_add (reg.killed_le fine (isDef _) (isDef _) (y j.le_succ) p le all)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 few) (excess_nonneg₃ ..)))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  refine (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ irr) z) (mul_le_mul_of_nonneg_left (key R y isDef top lasts) (Nat.cast_nonneg _))).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]; push_cast; linarith [mul_le_mul_of_nonneg_right big e0]

end Family

theorem Bounds.exists_embeds (c : Bounds d) (r : ℕ) (p : 0 < μ) (l : t ≤ 1) : ∃ k, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H : (convex P).Convex}
    {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {x : F.Axis}, 𝒟.IsFine → 𝒟.IsGood x c → x.r = r → 𝒟.Embeds x.i μ t k := by
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (tsub_pos_of_lt (c.last μ).2.1) (r + 1)
  obtain ⟨n, h⟩ := Archimedean.arch 1 q
  replace h : 1 ≤ t + n • δ := le_add_left h
  induction n generalizing t with
  | zero => obtain rfl := l.antisymm (by simpa using h); exact ⟨1, fun _ _ _ => Family.embeds_one _ _ _⟩
  | succ n ih =>
    obtain rfl | lt := l.eq_or_lt
    · exact ih le_rfl le_self_add
    have eq : t + min δ (1 - t) = min (t + δ) 1 := by rw [← min_add_add_left, add_tsub_cancel_of_le l]
    have one := eq.trans_le (min_le_right ..)
    obtain ⟨k, ih⟩ := ih one (by rw [eq, ← min_add_add_right, add_assoc, ← succ_nsmul']; exact le_min h le_self_add)
    obtain ⟨m, big⟩ := exists_nat_ge (3 * 2 ^ (r + 1) * ((r + 2) * (|c.C (c.last μ)| * (2 / μ))))
    refine ⟨m + (r + 1) * k, fun fine good e => ?_⟩
    subst e
    exact (ih fine good rfl).lower fine (good.reg (one_pos.trans (c.last μ).2.1) (c.last μ).2.2).some (good.small_chain_kernels p) (lt_min q (tsub_pos_of_lt lt)) one
      (le_trans (by gcongr; exact min_le_left ..) (lt_tsub_iff_left.1 small).le) (by positivity) big

end FormsAsCovers.Summit.Products.Lat
