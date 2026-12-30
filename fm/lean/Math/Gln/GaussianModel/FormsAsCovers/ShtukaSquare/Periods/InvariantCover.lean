import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.Statement
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.SectionEquations
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Projection

noncomputable section
namespace FormsAsCovers.Blur.Periods
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Powers FormsAsCovers.Blur.True FarHeightComposite
open GaussianFoundations.Laurent (Op OpHom UltraPower)
open Grand.Variety (late emb)
open Grand.Volume (vol ofMap)
open Grand.Chow (of)
open scoped Pointwise Grand.Volume GaussianFoundations.Laurent

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {V : Submodule ℚ (Test (Fin n) ℝ)} {g : GL (Fin n) 𝔸} {δ : ℝ}

theorem total_prod (N) : (total 𝓖).prod N = N () := by rw [Compositum.prod_apply, Fintype.prod_unique]; exact (N ()).sys_source
theorem total_word (a) : (total 𝓖).word a = a () := by simp [Compositum.word, Compositum.op, total]; rfl

open Grand.Lower in
theorem exists_tinySet (lin : g ∈ linearGL n) (two : 2 ≤ frank n) (p : 0 < δ) :
    ∃ η > 0, ∀ N, (total 𝓖).smallness.TinySet η N → (total 𝓖).smallness.TinySet δ (OpHom.ofFEmb (Sht.act _ g) '' N) := by
  classical
  obtain ⟨𝓖', le⟩ := Setting.exists_large two (𝓖.sights ∪ 𝓖.sights.image (·.act ⟨g, lin⟩))
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt p ((heights 𝓖.sights).card + 2)
  have z := mul_nonneg (heights 𝓖.sights).card.cast_nonneg e.le
  obtain ⟨η, q, h⟩ := exists_covers (Finset.subset_union_left.trans le) e
  have fix (A : (Sht (matrices L) n).Sub Unit) (m : Sht.consts _ n A) := Lower.act_const g m
  have keep {ι : Type} [Finite ι] {A : (Sht (matrices L) n).Sub ι} (m : Sht.consts _ n A) : Sht.consts _ n (Sht.act _ g A) := (Lower.act_const g m).symm ▸ m
  refine ⟨min η ε, lt_min q e, ?_⟩
  rintro N ⟨X, A, r, o, sub, x, M, m, c⟩
  obtain ⟨Y, y, l⟩ := h (M ()) (m ()).1 ((m ()).2.trans (min_le_left ..))
  rw [total_prod] at c
  refine ⟨_, _, rep_emb keep r, Finset.mem_image.2 ⟨1, o, map_one _⟩, by simpa only [Finset.coe_image] using Set.image_mono sub, over_sysMap fix x, fun _ => sysMap (Sht.act _ g) Y,
    fun _ => ⟨over_sysMap fix y.1, (Finset.sum_le_card_nsmul _ _ ε (forall_heights.2 fun s m => ?_)).trans (by rw [nsmul_eq_mul]; linarith)⟩, ?_⟩
  · exact (tilt_sysMap ..).trans_le ((Count.Sizes.le_tilt _ (mem_heights (le (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)))) _ zero_le_one).trans y.2)
  rw [total_prod]
  refine ((l keep).trans (show Sys.Covers (Sht.consts _ n) (min η ε) (sysMap (Sht.act _ g) (M ())) (sysMap (Sht.act _ g) X) from fun C o Λ z => ?_)).mono
    (by linarith [min_le_right η ε])
  have e : sysMap (Sht.act _ g) (sysMap (Sht.act _ g⁻¹) C) = C := by obtain ⟨N, A, rfl⟩ := C.exists_rep; simp
  rw [← e, ← map_mul, ← map_mul, hull_sysMap fix, hull_sysMap fix]
  exact c _ (over_sysMap (fun _ => Lower.act_const _) o) Λ z

theorem exists_numbers {R} (𝓢 : (total 𝓖).smallness.Stable late ((total 𝓖).ruler R)) : ∃ e : 𝓢.D = (2 * frank n : ℕ), ∃ c > 0,
    ∀ z, ((total 𝓖).numbers 𝓢 e).num (Chow.map (AddMonoidHom.single (fun _ : Unit => 𝓖.factor.E) ()) z) = c * 𝓖.numbers.num z := by
  obtain ⟨d, e⟩ := Compositum.exists_nat _ 𝓢
  have q := (R ()).polytope
  have one := (total 𝓖).vol_ruler 𝓢 e
  rw [Fintype.sum_unique] at one
  have lo : 2 * frank n ≤ d := Nat.cast_le.1 (e ▸ Shtuka.le_dim (fun _ => 𝓖.isSharp) 𝓢 () fun C m => ⟨C, m, rfl⟩ :)
  obtain rfl : 2 * frank n = d := lo.antisymm <| not_lt.1 fun lt => by
    have le (t : ℕ) : t ^ d ≤ (t + 1) ^ (2 * frank n) := by
      have := (total 𝓖).vol_le_ratio 𝓢 e () q (q.nsmul t) .zero (R ()).nonneg (nsmul_nonneg (R ()).nonneg t) le_rfl (R ()).big
      rw [add_zero, add_zero, ← succ_nsmul', Lower.vol_nsmul _ q, show lift (𝓕 := fun _ : Unit => 𝓖.factor) () (t • (R ()).Q) = t • lift () (R ()).Q from rfl,
        Lower.vol_nsmul _ (isPolytope_lift q), one, mul_one, mul_comm (1 / _), mul_assoc, mul_one_div_cancel (R ()).big.ne', mul_one] at this
      exact mod_cast this
    obtain ⟨t, l⟩ := exists_gt (2 ^ (2 * frank n))
    have p := Nat.zero_lt_of_lt l
    have := ((Nat.pow_le_pow_right p lt).trans (le t)).trans (Nat.pow_le_pow_left (show t + 1 ≤ t * 2 by omega) _)
    rw [Nat.pow_succ, mul_pow] at this
    exact l.not_ge (Nat.le_of_mul_le_mul_left this (by positivity))
  have pos : 0 < 2 * frank n := Nat.mul_pos two_pos (fieldRank_pos n)
  obtain ⟨c, eq⟩ := (total 𝓖).exists_num_eq 𝓢 e () (m := 0) (T := 0) pos rfl (·.elim0)
  simp only [Fin.prod_univ_zero, mul_one] at eq
  refine ⟨e, c, pos_of_mul_pos_left (one_pos.trans_eq (one.symm.trans ?_)) (R ()).big.le, eq⟩
  rw [Grand.Volume.vol, Grand.Volume.vol, ← mul_div_assoc, ← eq, map_pow (Chow.map _), Chow.map_of _ q.toric]; rfl

variable (V) in
def include' : exponents V →ₗ[ℚ] V := (AddMonoidHom.mk' (fun ψ : exponents V => (⟨ψ.1.val, ψ.2⟩ : V)) fun _ _ => rfl).toRatLinearMap

variable {C : Cone (Sht.Ground L n) (Op (Sht (matrices L) n)) V} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {γ : 𝔾 → C.G →ₒ C.G} {H : Type} [Group H] [DistribMulAction H (exponents V)]

set_option maxHeartbeats 1600000 in
theorem Acts.exists_invariant (A : Acts 𝓖 C γ) (two : 2 ≤ frank n) (r : H →* 𝔾) (act : ∀ h (ψ : exponents V), (h • ψ).1 = (r h).1 • ψ.1) :
    ∃ (Y : Numbers (exponents V) (2 * frank n)) (c : ℝ), 0 < c ∧ (∀ z, Y.num z = c * 𝓖.numbers.num (Chow.map (exponents V).subtype.toAddMonoidHom z)) ∧
      ∃ (J : Type) (U : Ultrafilter J) (B : Bases (Sht.Ground L n) C.G Y U), (∀ ψ, B.x ψ = C.x (include' V ψ)) ∧ Invariant B (Narrow 𝓖 C) fun h => γ (r h) := by
  obtain ⟨R⟩ : Nonempty (Unit → 𝓖.factor.Ruler) := inferInstance
  obtain ⟨𝓢⟩ : Nonempty ((total 𝓖).smallness.Stable late ((total 𝓖).ruler R)) := inferInstance
  obtain ⟨e, c, pc, eq⟩ := exists_numbers 𝓢
  let f := (exponents V).subtype.toAddMonoidHom
  have num (z) : (((total 𝓖).numbers 𝓢 e).comap (toFactor 𝓖 V)).num z = c * 𝓖.numbers.num (Chow.map f z) := by rw [← eq, Numbers.comap_num, toFactor, Chow.map_comp]; rfl
  have inj : Function.Injective (include' V).toAddMonoidHom := fun _ _ h => Subtype.ext (Exponent.ext (congrArg Subtype.val h))
  obtain ⟨𝔏, lim, reads, sizes, small⟩ := exists_covering (total 𝓖) 𝓢 e (toFactor 𝓖 V) (x := C.x.compAddMonoidHom (include' V).toAddMonoidHom)
    (fun g _ => (C.out.scalar _).2 g) (adjoins_comp C.out.adjoins inj) (by omega)
  have same : sizes.Narrow = Narrow 𝓖 C := by ext δ N; rw [Covering.Sizes.Narrow, small]; rfl
  obtain ⟨J, U, B, ex, base, keeps⟩ := exists_bases sizes
  rw [same] at base keeps
  have hx (h ψ) : γ (r h) (C.x (include' V ψ)) = C.x (include' V (h • ψ)) := (A.hom_x ..).trans (congrArg _ (Subtype.ext (congrArg Exponent.val (act h ψ)).symm))
  have ex (ψ) : B.x ψ = C.x (include' V ψ) := DFunLike.congr_fun ex ψ
  have one : γ 1 = .id _ := C.out.ext (fun a => (A.hom_emb ..).trans (congrArg _ (Op.graph_inj.1 (by simp)))) fun v => (A.hom_x ..).trans (congrArg _ (Subtype.ext (one_smul ..)))
  have mul (g h) : γ (g * h) = (γ g).comp (γ h) := C.out.ext (fun a => show _ = γ g (γ h _) by
    simp only [A.hom_emb]; exact congrArg _ (Op.graph_inj.1 (by simp [Sht.act_act _ (A.lin g.2) (A.lin h.2)]))) fun v => show _ = γ g (γ h _) by
      simp only [A.hom_x]; exact congrArg _ (Subtype.ext (mul_smul g.1 h.1 v.1))
  refine ⟨_, c, pc, num, J, U, B, ex, ⟨fun ⟨g, t, fin, sub, h⟩ l => ⟨g, t, fin, sub, h.mono fun _ h => h.mono l⟩,
    fun k _ _ ⟨g, t, fin, sub, h⟩ => ⟨g * k⁻¹, t, fin, by simpa only [Set.image_image, mul_smul, inv_smul_smul] using sub, h⟩⟩,
    fun s => by rw [map_one, one]; rfl, fun g h s => by rw [map_mul, mul]; rfl, fun g a => ?_, fun g φ => (congrArg _ (ex φ)).trans ((hx ..).trans (ex _).symm),
    fun g => base _ ⟨_, (g • ·), A.hom_emb _, hx g, fun ψ => ?_, small ▸ fun δ => exists_tinySet (A.lin (r g).2) two⟩, keeps, fun g Q q => ?_⟩
  · change γ (r g) (emb _ C.G a) = emb _ C.G a
    rw [← C.out.adjoins.tower, A.hom_emb]
    exact congrArg _ (Op.graph_inj.1 ((Laurent.graph_ofFEmb ..).trans (Lower.act_const _ ((Grand.Volume.const_iff (Sht.consts (matrices L) n)).2 ⟨a, rfl⟩))))
  · change ((total 𝓖).monos 𝓢).Mono (toFactor 𝓖 V (-(g • ψ))) (OpHom.ofFEmb (Sht.act _ (r g).1) ∘ (total 𝓖).units (toFactor 𝓖 V) (-ψ))
    rw [← smul_neg]; generalize -ψ = ψ
    obtain rfl | ne := eq_or_ne ψ 0
    · rw [smul_zero, map_zero]; convert ((total 𝓖).monos 𝓢).one; ext1; simp [Compositum.units]
    rw [show (total 𝓖).units (toFactor 𝓖 V) ψ = fun j => ofMap (𝓖.u ψ.1 j).rep.1 from (dite_eq_right ne).trans (total_word _)]
    have := (total 𝓖).mono_word 𝓢 (ψ := toFactor 𝓖 V (g • ψ)) fun _ => ⟨_, by simpa [toFactor, act] using A.suits.agrees (r g) ψ.1, rfl⟩
    simpa only [total_word, Grand.Volume.ofMap_hom] using! this
  have := 𝓖.num_act two (A.lin (r g).2) (fun _ G => Q (G.comp f)) fun _ => q.comp f
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, A.det _ (r g).2, one_pow, one_mul] at this
  rw [Grand.Volume.vol, Grand.Volume.vol, num, num, map_pow (Chow.map _), map_pow (Chow.map _), Chow.map_of _ q.toric, Chow.map_of _ (isPolytope_push q g).toric, ← this]
  congr 5; ext G; exact congrArg Q (AddMonoidHom.ext fun ψ => congrArg G (act g ψ))

end FormsAsCovers.Blur.Periods
