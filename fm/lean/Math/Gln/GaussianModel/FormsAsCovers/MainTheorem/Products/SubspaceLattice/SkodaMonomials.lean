import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.TameFormulaUnions

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e e' g δ : Point} {W : Stage F}
  {N A : W.Sub} {I J : W.Part} {𝒟 : Family W}

open Stage

section

variable {Y : X.Over} {M : Y.Mod H} {a b c v u : Deg H} {V : Submodule Y.Cᵐᵒᵖ (M.obj a)}

theorem gen_le {N : GradedSubmodules M} (h : V ≤ N.1 a) : GradedSubmodules.gen V ≤ N := fun _ => iSup₂_le fun _ _ => Submodule.map_le_iff_le_comap.2 (h.trans (N.2 ..))

theorem le_gen (V : Submodule Y.Cᵐᵒᵖ (M.obj a)) : V ≤ (GradedSubmodules.gen V).1 a := le_iSup₂_of_le 1 (sub_self a ▸ SetLike.one_mem_graded _) (by simp)

theorem act_mem_gen {w} (m : w ∈ V) (b x) : M.act a b x w ∈ (GradedSubmodules.gen V).1 b := GradedSubmodules.act_mem (GradedSubmodules.gen V) (le_gen V m) b x

theorem Divides.gen {κ : Type} [Fintype κ] {z : κ → _} (h : Divides Y z v u) (k : IsConvex (c - a - u).1) (e : c + v = b) :
    (GradedSubmodules.gen V).1 b ≤ ⨆ j, ((GradedSubmodules.gen V).1 c).map (M.act c b (Y.all.of v (z j))).hom := iSup₂_le fun x m => by
  obtain ⟨s, n, q⟩ := h.out k _ (sec_of (value_mem m) (by simp [← e]; module))
  replace n j : s j ∈ Y.all.sec ↑(c - a) := sec_of (n j)
  have e : v + (c - a) = b - a := by rw [← e]; abel
  rintro _ ⟨w, l, rfl⟩
  rw [← of_value m, ← q, of_sum fun j _ => e ▸ Y.all.mul (h.mem j) (n j), map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine sum_mem fun j _ => Submodule.mem_iSup_of_mem j ⟨_, GradedSubmodules.act_mem _ (le_gen V l) c (Y.all.of (c - a) (s j)), ?_⟩
  rw [of_mul (h.mem j) (n j) e, M.act_mul _ _ (of_mem ..) (sub_add_cancel c a)]; rfl

end

theorem exists_dividing {v u : ι → P → ℝ} {m : ℕ} (c : ∀ n, IsConvex (v n)) (k : ∀ n, IsConvex (u n - d • v n)) (Y : ι → X.Over) :
    ∃ (κ : Type) (_ : Fintype κ), ∀ n, ∃ z : κ → _, Divides (Y n) z (m • v n) (u n) := by
  induction m with
  | zero => exact ⟨Unit, inferInstance, fun n => ⟨_, (zero_nsmul (v n)).symm ▸ divides_one ..⟩⟩
  | succ m h =>
    obtain ⟨κ, _, h⟩ := h
    exact ⟨_, inferInstance, fun n => ⟨_, (succ_nsmul (v n) m).symm ▸ (h n).choose_spec.mul ((exists_divides _ (c n)).choose_spec.mono (k n)) (c n)⟩⟩

theorem Point.Pos.exists_part (p : g.Pos) (e : Point) (C : ℝ) : ∃ m : ℕ, 0 < m ∧ ∀ i, C * ((m : ℚ≥0)⁻¹ • e) i ≤ 1 * (g i : ℝ) :=
  ((eventually_gt_atTop 0).and (eventually_all.2 fun i => ((tendsto_const_div_atTop_nhds_zero_nat (C * e i)).eventually_le_const
    (NNRat.cast_pos.2 (p i))).mono fun m h => by convert h using 1 <;> simp; ring)).exists

theorem Stage.exists_dividing (W : Stage F) (e) (p : δ.Pos) :
    ∃ (κ : Type) (_ : Fintype κ) (z : κ → W.Scalar e), ∀ n, Divides _ (fun j => (z j).1 n) (F.deg e n) (F.deg δ n) := by
  obtain ⟨m, q, l⟩ := p.exists_part e d
  obtain ⟨κ, _, h⟩ := Lat.exists_dividing (m := m) (u := fun n => F.deg δ n) (F.convex_deg ((m : ℚ≥0)⁻¹ • e)) (fun n => conv (F.convex_sub l n) (by push_cast; module)) W.Y
  have k n : m • (F.deg ((m : ℚ≥0)⁻¹ • e) n).1 = F.deg e n := by
    simp [Frame.deg, ← Nat.cast_smul_eq_nsmul ℝ, Finset.smul_sum, smul_smul, q.ne', -nsmul_eq_mul]
  simp only [k] at h
  choose z h using h
  exact ⟨κ, _, fun j => ⟨(z · j), fun n => (h n).mem j⟩, h⟩

variable (F) in
def Frame.kept (δ : Point) : AddSubmonoid Point where
  carrier := {e | ∃ (κ : Type) (_ : Fintype κ) (φ : ι → κ → X.E F.n₀), (∀ n j p, X.val _ p (φ n j) ≤ (F.deg e n).1 p) ∧
    ∀ n Y, Divides Y (Lat.unit Y <| φ n ·) (F.deg e n) (F.deg δ n)}
  zero_mem' := ⟨Unit, inferInstance, 0, by simp, fun _ _ => by simpa using divides_one ..⟩
  add_mem' := fun ⟨_, _, φ, a, h⟩ ⟨_, _, ψ, b, k⟩ => ⟨_ × _, inferInstance, fun n j => φ n j.1 + ψ n j.2,
    fun n j p => by simpa [F.deg_add] using add_le_add (a n j.1 p) (b n j.2 p), fun n Y => by simpa [F.deg_add, unit_add] using (h n Y).mul (k n Y) (F.convex_deg ..)⟩

theorem Frame.mem_kept (p : δ.Pos) (a : e .round = 0) (b : e .rest = 0) : e ∈ F.kept δ := by
  have key (x : F.Axis) : x.i.by (e x.i) ∈ F.kept δ := by
    obtain ⟨m, q, l⟩ := p.exists_part (x.i.by (e x.i)) ((d + 1) ^ Fintype.card (Fin (x.r + 1)))
    rw [← Pi.single_smul] at l
    convert (F.kept δ).nsmul_mem (x := x.i.by ((m : ℚ≥0)⁻¹ • e x.i)) ⟨_, inferInstance, _, fun n j p => (x.greatest _ n p).2 ⟨j, rfl⟩,
      fun n Y => (divides_units Y (x.greatest _ n)).mono (conv (F.convex_sub l n))⟩ m
    simp [← Pi.single_smul, q.ne', ← Nat.cast_smul_eq_nsmul ℚ≥0, -nsmul_eq_mul]
  convert add_mem (add_mem (key F.first) (key F.second)) (add_mem (key F.fastAxis) (key F.slowAxis))
  funext i; cases i <;> simp [a, b]

namespace Family

theorem Def.sits_span (h : W.plain.Def g I) (k : ∀ δ : Point, δ.Pos → ∃ (κ : Type) (_ : Fintype κ) (z : κ → W.Scalar e),
    (∀ n, Divides _ (fun j => (z j).1 n) (F.deg e n) (F.deg δ n)) ∧ ∀ j, Sits (g + e) ((z j).endo.map I) J) : Sits (g + e) (Stage.span e I) J := by
  refine .iSup_le fun x => .of_frequently (frequently_image _ (((eventually_mem I).and_frequently h.frequently).mono fun N ⟨m, f⟩ => le_of_forall_pos_le_add fun η p => ?_))
  obtain ⟨δ, p, w, l⟩ := f.isTame.exists_small h.has p
  obtain ⟨κ, _, z, dv, s⟩ := k δ p
  have le : x.endo.push (w.endo.push N) ≤ ⨆ j, (z j).endo.push N := fun n b => by
    rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
    rw [Sub.iSup_apply]
    exact ((dv n).gen (V := (N n).1 (b - F.deg e n - F.deg δ n)) (conv (convex P).Convex.zero_mem) (sub_add_cancel b _)).trans
      (iSup_mono fun _ => Submodule.map_mono (gen_le le_rfl _)) (GradedSubmodules.act_mem (GradedSubmodules.gen _) (act_mem_gen m _ _) _ _)
  have : Sits (g + e) (x.endo.map (.principal (w.endo.push N))) J := (Sits.iSup_le s).mono (by
    rw [Endo.map_principal, Order.Ideal.principal_le_iff]
    refine Order.Ideal.lower _ le ?_
    rw [← Finset.sup_univ_eq_iSup (f := fun j => (z j).endo.push N), SetLike.mem_coe, Order.Ideal.finsetSup_mem_iff]
    exact fun j _ => le_iSup (fun j => (z j).endo.map I) j (mem_image _ m)) le_rfl
  rw [← Endo.map_principal, zero_add]; exact ((Sits.of_le le_rfl).excess_le_excess₂ this).trans ((x.excess_scalar_map_le ..).trans l)

theorem Def.sits_span_span (h : W.plain.Def g I) (e e') : Sits (g + (e + e')) (Stage.span (e + e') I) (Stage.span e' (Stage.span e I)) := h.sits_span fun _ p => by
  obtain ⟨_, _, z, a⟩ := W.exists_dividing e p
  obtain ⟨_, _, x, b⟩ := W.exists_dividing e' p
  refine ⟨_ × _, inferInstance, fun j => (z j.2).mul (x j.1), fun n => ?_, fun j => .of_le ?_⟩
  · convert (b n).mul (a n) (F.convex_deg ..) using 1
    exacts [rfl, by simp [F.deg_add, add_comm]]
  · rw [Scalar.map_mul]; exact (map_le_span ..).trans (span_mono _ (map_le_span ..))

theorem Def.span_span (h : 𝒟.Def g I) (fine : 𝒟.IsFine) (e e') : exc (g + (e + e')) (Stage.span (e + e') I) (Stage.span e' (Stage.span e I)) = 0 :=
  ((fine.plain h).sits_span_span e e').eq

theorem Formula.exists_unit (h : W.plain.Formula g N) (t : ℚ≥0) :
    ∃ (g₀ : Point) (j k : ℕ), W.plain.Formula g₀ N ∧ g₀ + Dir.slow.by (j * g₀ .slow) = g ∧ k * g₀ .slow = t := by
  have p := h.isDef.has.pos .slow
  obtain ⟨j, e⟩ := Nat.exists_eq_add_one.2 (t / g .slow).den_pos
  have k := (t / g .slow).mul_den_eq_num
  refine ⟨Function.update g .slow (g .slow / (j + 1)), j, (t / g .slow).num, h.move (by simp +contextual) (by simpa), funext fun i => ?_, ?_⟩
  · cases i <;> simp; field_simp; ring
  · simp [← k, e]; field_simp

theorem Def.sits_slow (h : W.plain.Def g I) (t) : Sits (g + Dir.slow.by t) I (Stage.span (Dir.slow.by t) I) :=
  .of_frequently <| ((eventually_mem I).and_frequently h.frequently).mono fun N ⟨m, f⟩ => by
    obtain ⟨g, j, k, u, rfl, rfl⟩ := f.exists_unit t
    have := u.sits_slow (j + k)
    simp only [Nat.cast_add, add_mul, Pi.single_add] at this
    exact add_assoc g _ _ ▸ (this.trans (u.isDef.sits_span_span ..)).mono le_rfl (span_mono _ ((span_le ..).trans (Order.Ideal.principal_le_iff.2 m)))

theorem Def.size_slow (h : W.plain.Def g I) (t) : g .slow * I.size (g + Dir.slow.by t) = (g .slow + t) * I.size g :=
  tendsto_nhds_unique_of_frequently_eq ((large_size tendsto_id _).const_mul _) ((large_size tendsto_id _).const_mul _) <| h.frequently.mono fun N f => by
    obtain ⟨g, j, k, u, rfl, rfl⟩ := f.exists_unit t
    have := u.size_slow (j + k)
    simp only [Nat.cast_add, add_mul, Pi.single_add, ← add_assoc] at this
    simp only [id, this, u.size_slow]; simp; ring

end Family

theorem Stage.sits_top (p : g.Pos) (e) : Sits (g + e) (⊤ : W.Part) (span e ⊤) := by
  obtain ⟨m, q, l⟩ := p.exists_part e d
  rw [show e = m • (m : ℚ≥0)⁻¹ • e by simp [← Nat.cast_smul_eq_nsmul ℚ≥0, q.ne', -nsmul_eq_mul]]
  generalize (m : ℚ≥0)⁻¹ • e = v at l
  choose z h using fun n => exists_divides (W.Y n) (F.convex_deg v n)
  let x j : W.Scalar v := ⟨(z · j), fun n => (h n).mem j⟩
  clear q
  induction m with
  | zero => rw [zero_nsmul, span_zero]; exact .of_le le_rfl
  | succ m k =>
    rw [succ_nsmul, ← add_assoc]
    refine .trans (I' := .principal (⨆ j, (x j).endo.push ⊤)) ?_ ((k.span v).mono ?_ (span_span _ _ _))
    · rw [← Order.Ideal.principal_top]
      refine le_of_tendsto' (tendsto_excess₂ _ _ _) fun n => ?_
      rw [term_eq, relLength_eq_zero_of_le, zero_div]
      simp only [Sub.iSup_apply, Scalar.push_apply _ _ (F.deg_add ..).symm, Pi.top_apply, GradedSubmodules.top_apply, Submodule.map_top]
      exact ((h n).spans (δ := d • F.deg v n) (W.isTame.regular n) (conv (Divisors.add_mem (F.convex_sub l n) (F.convex_deg (m • v) n))
        (by rw [F.deg_add]; push_cast; module)) (F.convex_deg ..) (F.deg_add ..).symm).ge
    · rw [Order.Ideal.principal_le_iff, ← Finset.sup_univ_eq_iSup, Order.Ideal.finsetSup_mem_iff]
      exact fun j _ => map_le_span (x j) ⊤ (mem_image _ trivial)

end FormsAsCovers.Summit.Products.Lat
