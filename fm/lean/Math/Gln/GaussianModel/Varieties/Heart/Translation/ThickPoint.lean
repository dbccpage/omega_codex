import Gln.GaussianModel.Varieties.Jets.FinitelyManyPoints

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open RamanujanBound RamanujanBound.Variety MvPolynomial Jets Finset
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S]

theorem system_sub_mem (i) (q : _ → Qbar) (j l) : q j • (e.system i).val l - q l • (e.system i).val j ∈ pointIdeal X i q := by
  convert Ideal.mem_map_of_mem (aeval (R := Qbar) (e.system i).val) (Ideal.subset_span (s := {f | eval q f = 0 ∧ ∃ n, f.IsHomogeneous n})
    ⟨by simp [mul_comm], 1, (isHomogeneous_C_mul_X (q j) l).sub (isHomogeneous_C_mul_X (q l) j)⟩) using 1 <;> simp [Algebra.smul_def, pointIdeal]

theorem system_mem {i} {q : _ → Qbar} {j} (n : q j ≠ 0) (l) : (e.system i).val l ∈ .span {(e.system i).val j} ⊔ pointIdeal X i q := by
  rw [← inv_smul_smul₀ n ((e.system i).val l), ← add_sub_cancel (q l • (e.system i).val j) (q j • _)]
  exact Submodule.smul_of_tower_mem _ _ (Submodule.add_mem_sup (Submodule.smul_of_tower_mem _ _ (Ideal.mem_span_singleton_self _)) (system_sub_mem i q j l))

instance (i q) : X.Homog (pointIdeal X i q) := by
  rw [pointIdeal, Ideal.map_span]
  exact homog_span _ fun _ ⟨f, ⟨_, n, h⟩, w⟩ => ⟨_, w ▸ comp_aeval_apply _ e.reduce f ▸ e.reduce_mem (Blocks.aeval_mem_forms (A := Qbar) h)⟩

variable (X) in
theorem exists_saturated : ∃ a : S.ι → ℕ, ∀ (q : ∀ i, (S.factor i).Coords) (t b), a + t ≤ b → ∀ f ∈ X.deg (e.unit b),
    f ∈ sat (ball X (q · |>.1) t) → f ∈ ball X (q · |>.1) t := by
  obtain ⟨a, c, h⟩ := exists_terms (X := X)
  refine ⟨a, fun q t b le f m s => ?_⟩
  choose j n using fun i => Function.ne_iff.1 (q i).2.1
  obtain ⟨ι, T, h⟩ := h t b le j
  let ev := (ofCoords X q).eval
  have val (i j) : ev ((e.system i).val j) = (q i).1 j := congrFun (ofCoords_system q i) j
  have unit (b) : ev (mon e j b) ≠ 0 := by simpa [mon, val, prod_eq_zero_iff] using fun i z => absurd z (n i)
  let φ : (X.prod X).A →+* X.A := (Algebra.TensorProduct.productMap (.id Qbar X.A) ((Algebra.ofId ..).comp ev)).toRingHom
  have left a : φ ((X.fst X).ring a) = a := Algebra.TensorProduct.productMap_left_apply ..
  have right a : φ ((X.snd X).ring a) = algebraMap _ _ (ev a) := Algebra.TensorProduct.productMap_right_apply ..
  have ker : ball X (q · |>.1) 1 ≤ RingHom.ker ev := iSup_le fun i => (pow_one _).trans_le <| Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 fun f m =>
    (comp_aeval_apply _ ev f).trans (by simpa only [val] using! m.1)
  have zero r : ev ((T r).D.hom ((X.fst X).ring f)) = 0 := by
    obtain ⟨k, z⟩ := mem_sat.1 (along_mem_sat (.id X) (T r).kills (n := 1) (fun i => (add_comm ..).trans_le ((T r).lt i)) (Ideal.map_id _).le
      (sat_mono le_sup_left (map_mem_sat (X.fst X) s))) (mon e j 1) (e.irr_eq.ge (Ideal.prod_mem_prod fun i _ => Ideal.subset_span ⟨j i, (pow_one _).symm⟩))
    have w := (T r).D.along_cross (.id X) 1 ((X.fst X).ring f)
    rw [map_one, one_mul, one_mul, pair_fst] at w
    rw [w] at z
    simpa [unit] using ker z
  have thick : e.thick t ≤ (ball X (q · |>.1) t).comap φ := iSup_le fun i => Ideal.map_le_iff_le_comap.1 <| le_iSup_of_le i <| (Ideal.map_pow ..).trans_le <|
    Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun p => show φ _ ∈ pointIdeal .. by
      simpa only [Embedded.minor, map_sub, map_mul, left, right, val, Algebra.smul_def, mul_comm] using system_sub_mem i (q i).1 p.2 p.1) _
  have := Ideal.mem_comap.1 (thick (h f m))
  simp only [map_sub, map_mul, map_sum, left, right, zero, map_zero, zero_mul, sum_const_zero, sub_zero] at this
  exact (Ideal.unit_mul_mem_iff_mem _ (.map _ (.mk0 _ (by simp [unit])))).1 this

theorem koszulExact_of_bijective {σ : Type} [LinearOrder σ] {M : X.Mod} (s : X.System σ) (j) {g} (onto : ∀ n : ℕ, ∀ m ∈ M.deg (g + n • s.deg + s.deg), ∃ v ∈ M.deg (g + n • s.deg), s.val j • v = m)
    (inj : ∀ n : ℕ, ∀ m ∈ M.deg (g + n • s.deg), s.val j • m = 0 → m = 0) (p) : M.KoszulExact s.form p g := by
  intro c h z
  have mem T : c T ∈ M.deg (g + #T • s.deg) := by simpa using h.mem T
  choose b m k using fun T => onto #T (Koszul.contract j c T) (by
    unfold Koszul.contract; split_ifs with n
    exacts [zero_mem _, zsmul_mem (by simpa [n, add_smul, add_assoc] using mem (insert j T)) _])
  refine ⟨b, funext fun T => sub_eq_zero.1 (inj #T _ (sub_mem (sum_mem fun i n => zsmul_mem
    (M.smul_mem' (s.mem i) (m _) (by rw [← card_erase_add_one n]; module)) _) (mem T)) ?_)⟩
  have := Koszul.d_contract (fun i => (s.form i).val) j c T
  rw [z, ← show s.val j • b = _ from funext k, map_smul] at this
  simpa [Koszul.contract, smul_sub, sub_eq_zero] using this

variable (X) in
theorem exists_good_ball : ∃ a : S.ι → ℕ, ∀ (q : ∀ i, (S.factor i).Coords) (t), e.GoodFrom (X.O.quot (ball X (q · |>.1) t)) (e.unit (a + t)) := by
  refine (exists_saturated X).imp fun a h q t v => ?_
  choose j n using fun i => Function.ne_iff.1 (q i).2.1
  obtain ⟨j, rfl⟩ : ∃ l, S.axis l = j := ⟨(Fintype.equivFin _ j).succ, (Fin.cases_succ ..).trans (Equiv.symm_apply_apply ..)⟩
  have deg (v) (n : ℕ) : e.unit (a + t) + e.unit v + n • (e.axes 1).deg = e.unit (a + t + (v + n • 1)) := by simp only [e.unit_plus, e.unit_times, add_assoc]; rfl
  refine (Mod.good_iff_koszulExact (fun _ : Unit => e.axes 1) (by simpa using! e.polarises (u := 1) (by simp)) (R := .range (e.unit (a + t) + e.unit ·))
    fun _ ⟨v, w⟩ _ => ⟨v + 1, by simp only [← w, e.unit_plus, add_assoc]; rfl⟩).2 ?_ _ ⟨v, rfl⟩
  rintro _ ⟨v, rfl⟩ _ p
  refine koszulExact_of_bijective _ j (fun k => ?_) (fun k => ?_) p <;> rw [deg] <;> rintro _ ⟨f, m, rfl⟩
  · have all := e.unit_induction (C := fun v f => f ∈ ∏ i, (Ideal.span {(e.system i).val (S.axis j i)} ⊔ pointIdeal X i (q i).1) ^ v i)
      (by simp [Ideal.top_pow]) (by simp) (fun _ _ _ => add_mem)
      (fun v i l _ _ h => by simp only [Pi.add_apply, pow_add, prod_mul_distrib]; exact Ideal.mul_mem_mul h (by simpa [Pi.single_apply, -Ideal.one_eq_top] using system_mem (X := X) (n i) l)) ((e.unit_plus _ 1).symm ▸ m)
    replace all : f ∈ Ideal.span {(e.axes 1).val j} ⊔ ball X (q · |>.1) t := by
      rw [← Ideal.mem_quotient_iff_mem_sup, axes_val, mon, ← Ideal.prod_span_singleton]
      refine (show Ideal.mapHom (Ideal.Quotient.mk (ball X (q · |>.1) t)) _ ≤ Ideal.mapHom (Ideal.Quotient.mk (ball X (q · |>.1) t)) _ from ?_) (Ideal.mem_map_of_mem _ all)
      rw [map_prod, map_prod]
      refine prod_le_prod fun i _ => Ideal.map_le_iff_le_comap.2 fun f m => Ideal.mem_quotient_iff_mem_sup.2 ?_
      exact sup_le_sup (Ideal.span_singleton_pow ..).le (le_iSup _ i) (Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_le_pow_right (by simp; omega) m))
    obtain ⟨w, b, z, rfl⟩ := Ideal.mem_span_singleton_sup.1 all
    refine ⟨_, Mod.proj_mem _ _ (Submodule.Quotient.mk w), .trans ?_ (Mod.proj_of_mem (X.O.quot _) ⟨_, m, rfl⟩)⟩
    nth_rw 1 [← add_sub_cancel_right (e.unit _) (e.axes 1).deg, ← Mod.proj_smul _ ((e.axes 1).mem j)]
    exact congrArg _ ((Submodule.Quotient.eq _).2 (by simpa [mul_comm] using z))
  · refine fun z => (Submodule.Quotient.mk_eq_zero _).2 (h q t _ le_self_add f m (mem_sat_prime.2 fun Q p le => e.irr_le_iff.2 ?_))
    obtain ⟨i, -, k⟩ := p.prod_mem_iff.1 (axes_val e 1 j ▸ le _ ((Submodule.Quotient.mk_eq_zero _).1 z))
    exact ⟨i, fun l => sup_le (Q.span_singleton_le_iff_mem.2 (p.mem_of_pow_mem _ k))
      (p.le_of_pow_le (n := t i) fun _ m => le _ (Ideal.mul_mem_right _ _ (Ideal.mem_iSup_of_mem i m))) (system_mem (n i) l)⟩

end GaussianVarieties.Heart
