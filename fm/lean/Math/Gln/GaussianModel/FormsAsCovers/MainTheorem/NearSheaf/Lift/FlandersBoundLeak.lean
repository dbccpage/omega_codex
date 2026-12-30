import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ThickAmbientSpaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Flanders

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology
open scoped ENNReal

section
variable {L ι κ : Type} [OpField L] {N N' : Submodule Lᵐᵒᵖ (ι → L)} {x y : L} {S : Set Site}

abbrev times (y : L) : Module.End Lᵐᵒᵖ (ι → L) := DistribSMul.toLinearMap Lᵐᵒᵖ _ y

variable (N N') in
def quotientImageDimLeak (y : L) : ℝ≥0∞ := Rk (N.map (times y)) N'

variable (S N) in
def LiesOn : Prop := ∀ ⦃x : L⦄, Lies Sᶜ x → ∀ ξ ∈ N, x • ξ ∈ N

theorem quotientImageDimLeak_eq_zero (h : ∀ ξ ∈ N, y • ξ ∈ N') : quotientImageDimLeak N N' y = 0 :=
  nonpos_iff_eq_zero.1 ((Rk.mono_left (Submodule.map_le_iff_le_comap.2 h)).trans_eq (Rk.self N'))

theorem quotientImageDimLeak_add_le (x y) : quotientImageDimLeak N N' (x + y) ≤ quotientImageDimLeak N N' x + quotientImageDimLeak N N' y := le_trans (Rk.mono_left (by
  rintro _ ⟨ξ, m, rfl⟩; exact Submodule.mem_sup.2 ⟨_, ⟨ξ, m, rfl⟩, _, ⟨ξ, m, rfl⟩, (add_smul x y ξ).symm⟩)) (Rk.sup_le_add ..)

theorem leak_invarianceDefect_sum_le (s : Finset κ) (x : κ → L) : quotientImageDimLeak N N' (∑ i ∈ s, x i) ≤ ∑ i ∈ s, quotientImageDimLeak N N' (x i) :=
  Finset.le_sum_of_subadditive _ (quotientImageDimLeak_eq_zero (by simp)).le quotientImageDimLeak_add_le s x

theorem quotientImageDimLeak_mul_le (M x y) : quotientImageDimLeak N N' (x * y) ≤ quotientImageDimLeak N M y + quotientImageDimLeak M N' x := by
  rw [quotientImageDimLeak, show times (x * y) = times (ι := ι) x ∘ₗ times y from LinearMap.ext (mul_smul x y), Submodule.map_comp]
  exact (Rk.triangle ..).trans (add_le_add (Rk.map_le ..) le_rfl)

theorem quotientImageDimLeak_inv (g : N.FG) (u : Lˣ) : quotientImageDimLeak N N ↑u⁻¹ = quotientImageDimLeak N N u := by
  have swap := Rk.swap (X := N) (Y := N.map (times u.1)) bot_le bot_le
  rw [Rk.map_bot, (LinearMap.ker_eq_bot (f := times u.1)).2 u.isUnit.smul_bijective.1, ENNReal.add_left_inj (Rk_ne_top g _)] at swap
  refine .trans ?_ swap
  rw [quotientImageDimLeak, Rk.map_left]
  exact congrArg _ (Submodule.map_equiv_eq_comap_symm (DistribMulAction.toLinearEquiv Lᵐᵒᵖ (ι → L) u) N).symm

theorem leak_invarianceDefect_le_add_mul_right (g : N.FG) (u : IsUnit y) (x) : quotientImageDimLeak N N' x ≤ quotientImageDimLeak N N y + quotientImageDimLeak N N' (x * y) := by
  obtain ⟨u, rfl⟩ := u
  simpa [quotientImageDimLeak_inv g] using quotientImageDimLeak_mul_le (N := N) (N' := N') N (x * u) ↑u⁻¹

theorem leak_invarianceDefect_le_add_mul_left (g : N'.FG) (u : IsUnit y) (x) : quotientImageDimLeak N N' x ≤ quotientImageDimLeak N N' (y * x) + quotientImageDimLeak N' N' y := by
  obtain ⟨u, rfl⟩ := u
  simpa [quotientImageDimLeak_inv g] using quotientImageDimLeak_mul_le (N := N) (N' := N') N' ↑u⁻¹ (u * x)

theorem leak_invarianceDefect_le_smul (c : S.Countable) (a : LiesOn N S) (b : LiesOn N' S) {g : 𝔖} (fix : ∀ t ∈ S, g t = t) (y) : quotientImageDimLeak N N' y ≤ quotientImageDimLeak N N' (g • y) := by
  obtain ⟨_, ⟨u, rfl⟩, o, e⟩ := exists_swap_of_countable g (fun _ : Unit => y) c fix
  have o' : Lies Sᶜ u⁻¹.1 := o.of fun g e => Units.eq_inv_of_mul_eq_one_left (by nth_rw 1 [← e]; rw [← smul_mul', u.mul_inv, smul_one])
  nth_rw 1 [← u.inv_mul_cancel_left y, e ()]
  grw [quotientImageDimLeak_mul_le N', quotientImageDimLeak_mul_le N, quotientImageDimLeak_eq_zero (a o), quotientImageDimLeak_eq_zero (b o')]; simp

theorem leak_exists_invarianceDefect_le [Fintype ι] {ε : ℝ≥0∞} (p : ε ≠ 0) : ∃ δ > 0, ∀ y, ‖y‖ ≤ δ → quotientImageDimLeak N N' y ≤ ε := by
  classical
  obtain ⟨δ, z, l⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.natCast_ne_top (Fintype.card ι)) p
  refine ⟨δ, z, fun y k => (Rk.mono (X' := Mx.img (Matrix.diagonal fun _ : ι => y)) (Y' := ⊥) ?_ bot_le).trans ?_⟩
  · rintro _ ⟨ξ, -, rfl⟩; exact ⟨ξ, funext fun i => Matrix.mulVec_diagonal ..⟩
  simp only [Mx.Rk_img, Mx.rk_diagonal, rkOf_field, Finset.sum_const]
  grw [k, ← l]; simp [mul_comm]

end

variable {P ι κ : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {D U : P → ℝ} {ε : ℝ≥0∞}

theorem smul_mem_sections₂ (g : 𝔖) {a} (m : a ∈ Y.secs D) : g • a ∈ Y.secs D := by
  obtain ⟨_, ⟨u, rfl⟩, -, e⟩ := Serves.out (K := Y.C) g ∅ (fun _ => a) countable_empty (by simp)
  replace e : emb Y.C _ u * a = g • a * emb Y.C _ u := e 0
  obtain ⟨c, k⟩ := UltraPower.mk_surjective late u.1
  obtain ⟨s, m, rfl⟩ := m
  have : emb Y.C _ u * Y.fn s ∈ Y.secs D := ⟨Y.const c * s, zero_add D ▸ Y.all.mul (Y.const_mem_sec c) m, (map_mul Y.fn ..).trans (by rw [Y.fn_const, k])⟩
  have := (Y.secs D).smul_mem (MulOpposite.op u⁻¹.1) ((congrArg (· ∈ Y.secs D) e).mp this)
  rwa [Variety.smul_eq, mul_assoc, ← map_mul, MulOpposite.unop_op, u.mul_inv, map_one, mul_one] at this

namespace Room
variable (𝕊 : Room Y) {N N' : Submodule 𝕊.Lᵐᵒᵖ (ι → 𝕊.L)}

variable (U D N N') in
def Carries : Prop := ∀ ε > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ s ∈ Y.all.sec (D + δ • U), quotientImageDimLeak N N' (𝕊.σ s) ≤ ε

theorem lies_off (k : 𝕊.L) : Lies 𝕊.Sᶜ (ev k) := (lies_ev k).mono (disjoint_halves.mono_right 𝕊.thick.subset).subset_compl_right

variable [Fintype ι]

theorem Carries.tendsto {𝕊 : Room Y} {N N' : Submodule _ (ι → 𝕊.L)} (h : 𝕊.Carries D U N N') (k : 𝕊.Carries 0 U N N) (g : N.FG) (c : IsConvex D) (big : X.IsBig U) :
    Tendsto (quotientImageDimLeak N N' <| 𝕊.act ·) (Y.nearby D) (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun ε p => by
  have z : 0 < ε / 3 := ENNReal.div_pos p.ne' (by simp)
  obtain ⟨η, q, small⟩ := leak_exists_invarianceDefect_le (N := N) (N' := N') z.ne'
  obtain ⟨δ, h, k, pos⟩ := ((h _ z).and ((k _ z).and self_mem_nhdsWithin)).exists
  replace big := big.smul pos
  filter_upwards [Y.eventually_fraction c big.convex big.pos (half_pos q)] with a ⟨τ, m, b, n, large, e⟩
  obtain ⟨c, l, u⟩ := Free.exists_unit τ
  grw [leak_invarianceDefect_le_add_mul_right g (u.map 𝕊.σ), k _ (by rw [zero_add]; exact add_mem m (Y.sec_le big.nonneg (Y.const_mem_sec c))),
    show 𝕊.act a * 𝕊.σ (τ + Y.const c) = 𝕊.σ b + 𝕊.act (a * Y.fn τ - Y.fn b + a * Y.fn (Y.const c)) by simp only [map_add, map_sub, map_mul, act_fn]; noncomm_ring,
    quotientImageDimLeak_add_le, h b n, small, ← add_assoc, ENNReal.add_thirds]
  grw [norm_hom, norm_add_le, rank_mul_le_right, Y.fn_const, OpHom.rank_map]; linarith

theorem leak_invarianceDefect_combination_le [Fintype κ] (o : LiesOn N 𝕊.S) (o' : LiesOn N' 𝕊.S) (h : ∀ a ∈ Y.secs D, quotientImageDimLeak N N' (𝕊.act a) ≤ ε) {b : κ → Y.Fn} (m : ∀ i, b i ∈ Y.secs D)
    (k : κ → 𝕊.L) : quotientImageDimLeak N N' (∑ i, 𝕊.act (b i) * ev (k i)) ≤ ε + ε := ENNReal.le_of_forall_pos_le_add fun η p _ => by
  obtain ⟨δ, z, l⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.natCast_ne_top (Fintype.card κ)) (ENNReal.coe_ne_zero.2 p.ne')
  obtain ⟨⟨a, mem⟩, max⟩ := Free.exists_greatest (C := 𝕊.L) (G := Y.secs D) (M := N) (by simpa using Rk.ne_top N ⊥)
    (.mk' (fun a : Y.secs D => N'.mkQ ∘ₗ times (𝕊.act a.1) ∘ₗ N.subtype) fun _ _ => by ext; simp [add_smul]) (ENNReal.coe_ne_zero.2 z.ne')
  replace max b (m : b ∈ Y.secs D) : quotientImageDimLeak (N ⊓ N'.comap (times (𝕊.act a))) (N.map (times (𝕊.act a)) ⊔ N') (𝕊.act b) ≤ δ := by
    simpa only [AddMonoidHom.mk'_apply, LinearMap.ker_comp, LinearMap.range_comp, Submodule.map_comp, Submodule.comap_comp, Submodule.range_subtype,
      Submodule.map_comap_subtype, Rk.map_map N'.mkQ, Submodule.ker_mkQ, quotientImageDimLeak] using max ⟨b, m⟩
  obtain ⟨g, far⟩ := exists_apart_copy k a
  obtain ⟨f, e, fix⟩ := Grand.Lift.exists_even g
  replace fix t m := fix t (𝕊.thick.subset m)
  have comm i : Commute (𝕊.act a) (ev (g • k i)) := let ⟨_, a, b⟩ := (far.apply i).symm
    ((𝕊.lies_act a).apart (lies_move _ b) ((disjoint_halves.symm.mono 𝕊.thick.subset (image_subset_range ..)).sup_left
      ((disjoint_image_iff TestsBoundedBy.even.injective).2 disjoint_compl_right))).commute
  have moves (x : 𝕊.L) : f • ev x = ev (g • x) := (Variety.smul_move (J' := g.toEmbedding.trans TestsBoundedBy.even) e x).trans
    ((move_move' ..).symm.trans (congrArg ev (move_eq _ (Nominal.lies x) fun _ _ => rfl)))
  have term i : quotientImageDimLeak (N ⊓ N'.comap (times (𝕊.act a))) (N.map (times (𝕊.act a)) ⊔ N') (f • (𝕊.act (b i) * ev (k i))) ≤ δ := by
    rw [smul_mul', 𝕊.smul_act e fix, moves]
    grw [quotientImageDimLeak_mul_le (N ⊓ N'.comap (times (𝕊.act a))), max _ (smul_mem_sections₂ g (m i)), quotientImageDimLeak_eq_zero, zero_add]
    refine fun ξ m => ⟨o (𝕊.lies_off _) _ m.1, ?_⟩
    change 𝕊.act a • _ • ξ ∈ N'
    rw [smul_smul, comm i, mul_smul]; exact o' (𝕊.lies_off _) _ m.2
  refine (leak_invarianceDefect_le_smul 𝕊.thick.countable o o' fix _).trans ?_
  rw [← one_mul (f • _), ← mul_one (f • _)]
  grw [quotientImageDimLeak_mul_le (N.map (times (𝕊.act a)) ⊔ N'), quotientImageDimLeak_mul_le (N ⊓ N'.comap (times (𝕊.act a))), Finset.smul_sum, leak_invarianceDefect_sum_le, Finset.sum_le_sum fun i _ => term i]
  have one : times (ι := ι) (1 : 𝕊.L) = .id := LinearMap.ext (one_smul _)
  rw [quotientImageDimLeak, quotientImageDimLeak, one, Submodule.map_id, Submodule.map_id, Rk.self_inf, ← Rk.map_left, Rk.sup_self, ← quotientImageDimLeak]
  grw [h a mem, ← l]; simp [add_right_comm, mul_comm]

theorem eventually_quotientImageDimLeak_sum_le (o : LiesOn N 𝕊.S) (o' : LiesOn N' 𝕊.S) (g : N'.FG) {n Q} (q : IsPolytope Q) (p : ε ≠ 0)
    (h : ∀ᶠ a in Y.nearby (Q ∘ X.val n), quotientImageDimLeak N N' (𝕊.act a) ≤ ε) (h₀ : ∀ᶠ a in Y.nearby 0, quotientImageDimLeak N' N' (𝕊.act a) ≤ ε) :
    ∀ᶠ A : Set Y.F in (Y.variety n).sections Q, ∀ (m : ℕ) (s : Fin m → A) (k : Fin m → 𝕊.L), quotientImageDimLeak N N' (∑ i, 𝕊.act (Y.embed (s i)) * ev (k i)) ≤ 4 * ε := by
  have c := X.isConvex (X.chart n).polytope
  obtain ⟨r, z, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((Y.eventually_mem_nearby (X.isConvex q) c h).and
    (Y.eventually_mem_nearby (Model.Near.zero (X := X)).convex c h₀))
  obtain ⟨t, pos⟩ := exists_rat_btwn (mem_Ioi.1 z)
  obtain ⟨h, h₀⟩ := sub pos
  have sec {D V} (v : V ∈ Y.nearby D) : ∀ a ∈ Y.secs D, a ∈ V := by
    rintro _ ⟨s, m, rfl⟩; exact Y.nearby_sec (l := pure ()) (s := fun _ => s) m v
  obtain ⟨δ, z, small⟩ := leak_exists_invarianceDefect_le (N := N) (N' := N') p
  filter_upwards [Y.eventually_cleared q (t := t) (mod_cast pos.1) z] with A clear m s k
  obtain ⟨τ, mem, u, -, y, l, e⟩ := clear ∅ countable_empty
  choose b mb w dvd e using fun i => Submodule.mem_sup.1 (e _ (Submodule.subset_span ⟨_, (s i).2, rfl⟩))
  choose v dvd using dvd
  have eq : 𝕊.act τ * ∑ i, 𝕊.act (Y.embed (s i)) * ev (k i) = ∑ i, 𝕊.act (b i) * ev (k i) + 𝕊.act y * ∑ i, 𝕊.act (v i) * ev (k i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc, ← add_mul, ← map_mul, ← map_add, ← dvd, e]
  grw [leak_invarianceDefect_le_add_mul_left g (u.map 𝕊.act), eq, quotientImageDimLeak_add_le, 𝕊.leak_invarianceDefect_combination_le o o' (sec h) mb, small _ (by grw [rank_mul_le_left, norm_hom, l]),
    show quotientImageDimLeak N' N' (𝕊.act τ) ≤ ε from sec h₀ τ (by rwa [zero_add])]
  exact le_of_eq (by ring)

end Room
end FormsAsCovers.Summit.Near
