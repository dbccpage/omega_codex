import Gln.GaussianModel.QuaternionForms.Length.Matrix.Law.Additivity

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

open MatrixLaw

variable {E E' K R ι κ μ ι' κ' : Type} [VField E] [VField E'] [OpField K] [NRing R] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  {β α : Type*} [MulAction 𝔖 β] {z : β} {s r t : ℝ}

namespace MatrixLaw
variable {M N : Type} [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [AddCommGroup N] [Module (𝒪 E)ᵐᵒᵖ N] {f : M →ₗ[(𝒪 E)ᵐᵒᵖ] N}

theorem share_comap (h : Surjective f) (X Y) : share (.comap f X) (.comap f Y) = share X Y := by
  rw [← share_map_left, Submodule.map_comap_eq_of_surjective h]

theorem share_map (h : Injective f) (X Y) : share (.map f X) (.map f Y) = share X Y := by
  rw [share_map_left, Submodule.comap_map_eq_of_injective h]

theorem share_pi (X Y : ι → Submodule (𝒪 E)ᵐᵒᵖ M) : share (.pi .univ X) (.pi .univ Y) = ∑ i, share (X i) (Y i) := by
  have (n) (X Y : Fin n → Submodule (𝒪 E)ᵐᵒᵖ M) : share (.pi .univ X) (.pi .univ Y) = ∑ i, share (X i) (Y i) := by
    induction n with
    | zero => exact share_eq_zero (Len.eq_zero (Subsingleton.elim ..).le)
    | succ n h =>
      rw [Fin.sum_univ_succ, ← h, ← share_prod, ← share_comap (Fin.consLinearEquiv (𝒪 E)ᵐᵒᵖ fun _ => M).surjective]
      congr 1 <;> ext <;> simp [Fin.forall_fin_succ]
  let e := Fintype.equivFin ι
  rw [← e.symm.sum_comp, ← this, ← share_comap (LinearEquiv.funCongrLeft (𝒪 E)ᵐᵒᵖ M e).surjective]
  congr 1 <;> ext <;> simp [e.forall_congr_left]

omit [Fintype ι] in
theorem pi_sup (X Y : ι → Submodule (𝒪 E)ᵐᵒᵖ M) : Submodule.pi .univ X ⊔ .pi .univ Y = .pi .univ fun i => X i ⊔ Y i := by
  refine le_antisymm (sup_le (Submodule.pi_mono (by simp)) (Submodule.pi_mono (by simp))) fun x m => ?_
  choose a h b k e using fun i => Submodule.mem_sup.1 (m i trivial)
  exact Submodule.mem_sup.2 ⟨a, fun i _ => h i, b, fun i _ => k i, funext e⟩

theorem mulϖ_pi (s : ℝ) : mulϖ s (⊤ : Submodule (𝒪 E)ᵐᵒᵖ (ι → 𝒪 E)) = .pi .univ fun _ => mulϖ s ⊤ := by ext; simp

theorem exists_lat_scalar [DecidableEq ι] (a : Matrix ι κ E) :
    ∃ (S : Matrix ι ι E) (c : E), Retract S S ∧ Like a c ∧ lat (S * a) = lat (diagonal fun _ => c) := by
  obtain ⟨d, e⟩ := exists_eq_lat (fg_lat a)
  obtain ⟨S, c, r, h⟩ := exists_conj_scalar d
  have : lat (S * a) = lat (diagonal fun _ => c) := by
    rw [lat_mul, e, ← lat_mul, ← h]
    exact le_antisymm (lat_le_lat.2 ⟨S, r.left, by rw [mul_assoc _ S, r.eq, mul_one]⟩) (lat_le_lat.2 ⟨S, r.left, rfl⟩)
  exact ⟨S, c, r, ⟨fun s => by simpa [(within_of_mul_eq_one (s := 0) (s' := 0) r.eq r.left (by simpa using r.left)).rks_mul_left] using rks_eq_of_lat this s⟩, this⟩

theorem exists_img_pi (a : Matrix ι κ (𝒪 E)) : ∃ (u : Module.End (𝒪 E)ᵐᵒᵖ (ι → 𝒪 E)) (c : 𝒪 E), Injective u ∧ Submodule.map u ⊤ = ⊤ ∧
    Like (val a) c ∧ (Mx.img a).map u = .pi .univ fun _ => img c := by
  classical
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨1, 1, injective_id, Subsingleton.elim .., ⟨by simp [Subsingleton.elim a 0]⟩, Subsingleton.elim ..⟩
  obtain ⟨S, c, ⟨r, p, -⟩, l, e⟩ := exists_lat_scalar (val a)
  obtain ⟨y, q, k⟩ := lat_le_lat.1 e.ge
  lift c to 𝒪 E using le_v_diagonal.1 (k ▸ v_mid p q (v_val a)) i
  lift S to Matrix ι ι (𝒪 E) using p
  have r : S * S = 1 := val_inj.1 (by rwa [val_mul, val_one])
  have i : Involutive (lin S) := fun x => by simp [r]
  refine ⟨lin S, c, i.injective, by simp [LinearMap.range_eq_top, i.surjective], l, ?_⟩
  rw [← img_mul, ← img_diagonal]
  rw [← val_mul, show (diagonal fun _ : ι => (c : E)) = val (diagonal fun _ => c) from (diagonal_map (map_zero (𝒪.incl E))).symm] at e
  exact le_antisymm (lat_val_le.1 e.le) (lat_val_le.1 e.ge)

end MatrixLaw

section
variable (a : Matrix ι κ (𝒪 E))

@[simp] theorem rk_val : rk (val a) = rk a := rk_map (φ := 𝒪.incl E) (fun _ => rfl) a

theorem rk_red : rk (a.map red) = Mx.rks 0 (val a) := by
  obtain ⟨q, h⟩ := exists_splits 0 (val a)
  lift q to Matrix κ ι (𝒪 E) using by simpa using h.inv
  have e : a.map red = (a * q * a).map red := Matrix.ext fun i j => red_eq_red.2 (by simpa [-val_mul, ← val_mul] using rks_eq_zero_iff.1 h.null i j)
  refine le_antisymm (by grw [e, rk_map_le, ← rk_val, val_mul, val_mul, h.rank_first]) ?_
  have := (saturated_push red (saturated_iff_img.2 ⟨a * q, val_inj.1 (by simpa only [val_mul] using h.idem_left), rfl⟩)).2
  simp only [push_img, Rk_img, rk_nonneg, ENNReal.ofReal_eq_ofReal_iff] at this
  grw [← h.rank_left, ← val_mul, rk_val, ← this, hom_mul, rk_mul_le_left]

theorem Len_top_img : Len ⊤ (Mx.img a) = Mx.len (val a) := by
  obtain ⟨u, c, i, t, l, e⟩ := exists_img_pi a
  rw [← Len.map_eq i, t, e, ← Submodule.pi_top .univ, Len.pi]; simp [l.len]

theorem Len_top_mulϖ_sup_img (s : ℝ) : Len ⊤ (mulϖ s ⊤ ⊔ Mx.img a) = .ofReal (Mx.lenTo s (val a)) := by
  obtain ⟨u, c, i, t, l, e⟩ := exists_img_pi a
  rw [← Len.map_eq i, Submodule.map_sup, map_mulϖ, t, e, mulϖ_pi, pi_sup, ← Submodule.pi_top .univ, Len.pi]
  simp [l.lenTo, QuaternionForms.Len_top_mulϖ_sup_img]

theorem Len_img_mulϖ (s : ℝ) : Len (Mx.img a) (mulϖ s ⊤) = Mx.poleAt s (val a) := by
  obtain ⟨u, c, i, t, l, e⟩ := exists_img_pi a
  rw [← Len.map_eq i, map_mulϖ, t, e, mulϖ_pi]; simp [l.poleAt, QuaternionForms.Len_img_mulϖ]

theorem share_mulϖ_img (p : 0 ≤ s) : share (mulϖ s ⊤) (Mx.img a) = .ofReal (card ι - Mx.rks s (val a)) := by
  obtain ⟨u, c, i, t, l, e⟩ := exists_img_pi a
  rw [← MatrixLaw.share_map i, map_mulϖ, t, e, mulϖ_pi, MatrixLaw.share_pi]; simp [l.rks, QuaternionForms.share_mulϖ_img p, ← mul_one_sub]

theorem share_top_img : share ⊤ (Mx.img a) = .ofReal (card ι - Mx.rks 0 (val a)) := by simpa using share_mulϖ_img a le_rfl

theorem share_img_mulϖ (s : ℝ) : share (Mx.img a) (mulϖ s ⊤) = ⨆ r < s, .ofReal (Mx.rks r (val a)) := by
  obtain ⟨u, c, i, t, l, e⟩ := exists_img_pi a
  rw [← MatrixLaw.share_map i, map_mulϖ, t, e, mulϖ_pi, MatrixLaw.share_pi]; simp [l.rks, QuaternionForms.share_img_mulϖ, ENNReal.mul_iSup]

theorem img_le_mulϖ : Mx.img a ≤ mulϖ s ⊤ ↔ s ≤ Mx.v (val a) := by
  simp only [img_eq_span, Submodule.span_le, Set.range_subset_iff, SetLike.mem_coe, mem_mulϖ_top_pi, le_v]; exact forall_comm

theorem mulϖ_le_img (p : 0 ≤ s) : mulϖ s ⊤ ≤ Mx.img a ↔ Mx.rks s (val a) = card ι := by
  have := Module.finitePresentation_of_surjective _ (Mx.img a).mkQ_surjective (by simp)
  rw [← (rks_le_rows ..).ge_iff_eq, ← sub_nonpos (a := (card ι : ℝ)), ← ENNReal.ofReal_eq_zero, ← share_mulϖ_img a p]
  exact ⟨fun h => share_eq_zero (Len.eq_zero h), le_of_share_eq_zero⟩

theorem isUnit_iff_within [DecidableEq ι] {a : Matrix ι ι (𝒪 E)} : IsUnit a ↔ Mx.Within 0 0 (val a) := by
  refine ⟨fun ⟨u, e⟩ => within_of_mul_eq_one (a' := val u.inv) (by rw [← val_mul]; simp [← e]) (v_val a) (by simp), fun h => ?_⟩
  obtain ⟨q, i, p⟩ := rks_eq_rows.1 (within_iff_rks.1 h).2
  lift q to Matrix ι ι (𝒪 E) using by simpa using p
  have i : a * q = 1 := val_inj.1 (by rwa [val_mul, val_one])
  exact ⟨⟨_, _, i, Mx.mul_eq_one_comm i⟩, rfl⟩

end

theorem lat_diagonal [DecidableEq ι] (d : ι → E) : lat (diagonal d) = .pi .univ fun i => (𝒪 E)ᵐᵒᵖ ∙ d i := by
  ext y
  simp [-MulOpposite.exists, lat, Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_singleton, funext_iff, diagonal_apply, Classical.skolem]

theorem closed_lat (a : Matrix ι κ E) : Len.Closed (lat a) := fun X h x m => by
  let N := lat a ⊔ (𝒪 E)ᵐᵒᵖ ∙ x
  have : IsLat (𝒪 E) N := saturated_bot_pi_field.isLat_of_fg ((fg_lat a).sup (Submodule.fg_span_singleton x))
  have g : ((lat a).comap N.subtype).FG := Submodule.fg_of_fg_map_injective _ N.injective_subtype (by simpa [N] using fg_lat a)
  exact closed_of_fg g (le_zero_iff.1 ((Len.comap_le ..).trans h.le)) (x := ⟨x, Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)⟩) m

theorem Rk_lat (a : Matrix ι κ E) : Rk (lat a) ⊥ = .ofReal (rk a) := by
  rw [← Rk_span_field, lat, Submodule.span_span_of_tower, ← img_eq_span]; simp

theorem MatrixLaw.exists_lat_pi [DecidableEq ι] (a : Matrix ι κ E) : ∃ (u : Module.End (𝒪 E)ᵐᵒᵖ (ι → E)) (c : E), Injective u ∧ Like a c ∧
    (lat (1 : Matrix ι ι E)).map u = (.pi .univ fun _ => (𝒪 E)ᵐᵒᵖ ∙ 1) ∧ (lat a).map u = .pi .univ fun _ => (𝒪 E)ᵐᵒᵖ ∙ c := by
  obtain ⟨S, c, r, l, e⟩ := exists_lat_scalar a
  refine ⟨(lin S).restrictScalars _, c, Involutive.injective fun x => by simp [r.eq], l, ?_, by rw [← lat_mul, e, lat_diagonal]⟩
  rw [← lat_mul, ← lat_diagonal]
  exact le_antisymm (lat_le_lat.2 ⟨S, r.left, by simp⟩) (lat_le_lat.2 ⟨S, r.left, by simp [r.eq]⟩)

theorem Len_lat_one [DecidableEq ι] (a : Matrix ι κ E) : Len (lat a) (lat (1 : Matrix ι ι E)) = Mx.pole a := by
  obtain ⟨u, c, i, l, t, e⟩ := exists_lat_pi a
  rw [← Len.map_eq i, t, e]; simp [l.pole, Len_span_one]

theorem Len_one_lat [DecidableEq ι] (a : Matrix ι κ E) : Len (lat (1 : Matrix ι ι E)) (lat a) = Mx.len a := by
  obtain ⟨u, c, i, l, t, e⟩ := exists_lat_pi a
  rw [← Len.map_eq i, t, e]; simp [l.len, Len_one_span]

theorem Len_lat_lat [DecidableEq ι] {d d' : Matrix ι ι E} (i : d' * d = 1) (a : Matrix ι κ E) : Len (lat a) (lat d) = Mx.pole (d' * a) := by
  rw [← Len_lat_one, ← i, lat_mul, lat_mul, Len.map_eq (LeftInverse.injective (g := lin d) fun x => by simp [Mx.mul_eq_one_comm i])]

variable {a : Matrix ι κ E} {b : Matrix κ μ E}

theorem len_mul_le (a : Matrix ι κ E) (b : Matrix κ μ E) : Mx.len (a * b) ≤ Mx.len a + Mx.len b := by
  classical
  simp only [← Len_one_lat]
  grw [Len.triangle _ (lat a), ← Len.map_le ((lin a).restrictScalars _) _ (lat b), ← lat_mul, ← lat_mul, Matrix.mul_one]

theorem lenTo_mul_le (h : 0 ≤ Mx.v a) (k : 0 ≤ Mx.v b) (s : ℝ) : Mx.lenTo s (a * b) ≤ Mx.lenTo s a + Mx.lenTo s b := by
  lift a to Matrix ι κ (𝒪 E) using h
  lift b to Matrix κ μ (𝒪 E) using k
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (by simp) (by simp)), ENNReal.ofReal_add (by simp) (by simp), ← val_mul]
  simp only [← Len_top_mulϖ_sup_img]
  refine (Len.triangle _ _ _).trans (add_le_add le_rfl (le_trans ?_ (Len.map_le (lin a) ..)))
  rw [Len.sup_left, Len.eq_zero le_sup_left, zero_add, Submodule.map_sup, map_mulϖ, ← img_mul]
  exact Len.mono (by simp [Mx.img]) (le_sup_of_le_right (by gcongr; exact le_top))

open MeasureTheory in
theorem exists_continuous_lenTo (c : K →ᵣ R) (a : Matrix ι κ R) (s : ℝ) :
    ∃ f : C(Pt R, ℝ), ∀ (E : Type) [VField E] (x : R →ᵣ 𝒪 E), Mx.lenTo s (val (a.map x)) = f x.pt := by
  obtain ⟨n, b, -, h⟩ := exists_rks_ring c a
  have : Continuous fun x : Pt R => x.lenTo s b := (continuous_apply_apply s b).comp continuous_induced_dom
  refine ⟨⟨fun x => n * x.lenTo s b + ∫ _ in Set.Ioc 0 s, (card ι - n : ℝ), by fun_prop⟩, fun E _ x => ?_⟩
  simp only [ContinuousMap.coe_mk, NHom.lenTo_pt, lenTo, Mx.lenTo, h]
  rw [← integral_const_mul, ← integral_add ((integrable (QuaternionForms.monotone_rks _) _).const_mul _) (integrable_const _)]
  congr; ext; ring

end QuaternionForms.Mx
