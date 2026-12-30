import Gln.GaussianModel.RankTwo.Points.Grid.Action.IntegralMatrices
import Gln.GaussianModel.RankTwo.Points.Grid.Defs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Level
import Gln.GaussianModel.RankTwo.Points.Rows.SizesAtPlaces

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations Maass Planes Lin.Sub ValuedField Filter Polynomial Grid.Action
open GaussianFoundations.Laurent (Op)
open GaussianFoundations.Motives (Qbar)
open Rows (IntegralAtPrime)

section
variable {K : Lin} [Tensor K] {S : Set Site} {T : K.Map Unit Unit} {N : K.Sub Unit}

theorem image_le_of_on (o : On S T.graph) (n : On Sᶜ N) : T.image N ≤ N := Lin.Map.image_le_iff.2 fun x k => by
  have : (T.graph ⊓ N.pow _).map .fst = N := eq_of_le_of_rk_le (map_le_iff.2 fun _ m => by simpa using mem_pow.1 (mem_inf.1 m).2 (.inl ())) <| by
    rw [rk_map_eq, rk_inf_pow (⟨S, o, n⟩ : Indep T.graph N)]
    · simp
    · intro x m e
      have h : T (fun i => x (.inl i)) = fun i => x (.inr i) := Lin.Map.mem_graph.1 (mem_inf.1 m).1
      rw [Mat.pull_app] at e; rw [e, map_zero] at h
      exact funext (Sum.rec (congrFun e) (congrFun h.symm))
  obtain ⟨y, m, rfl⟩ := this.ge k
  have h : T (fun i => y (.inl i)) = fun i => y (.inr i) := Lin.Map.mem_graph.1 (mem_inf.1 m).1
  simpa [h] using mem_pow.1 (mem_inf.1 m).2 (.inr ())

def toMap (f : Op K) : K.Map Unit Unit := have h := Op.exists_graph.1 ⟨f, rfl⟩; .ofGraph f.graph h.1 h.2

omit [Tensor K] in
@[simp] theorem graph_toMap (f : Op K) : (toMap f).graph = f.graph := by simp [toMap]

omit [Tensor K] in
@[simp] theorem toMap_apply (f : Op K) (x) : toMap f x = fun _ => f (x ()) := Lin.Map.rel_graph.1 (by rw [graph_toMap, Op.rel_graph])

variable [ValuedField K]

theorem image_eq (Y : K.Mod Unit) : (sub.onMap T).image Y = (sub T.graph).relImage Y := by simp [Lin.Map.image]

theorem opImage_eq (f : Op K) (Y) : Component.opImage f Y = (sub.onMap (toMap f)).image Y := by rw [image_eq, graph_toMap, Component.opImage]

theorem len_le_of_map (o : On S T.graph) (int : (sub.onMap T).image (ball 0) ≤ ball 0) (onto : T.range = ⊤) {M : K.Mod Unit} {v Θ : ℝ}
    (m : twist v M ≤ (sub.onMap T).image (ball 0)) {α : Type} (s : Finset α) {Z E A : α → K.Sub Unit} (k : ∀ r, T.image (Z r) ≤ E r) (n : On Sᶜ N)
    (a : ∀ r, On Sᶜ (A r)) : len (M ⊓ lat N) (s.inf fun r => ball Θ ⊔ sub (E r ⊔ A r)) ≤ len (lat N) (s.inf fun r => ball (Θ + v) ⊔ sub (Z r ⊔ A r)) := by
  have back : N = T.preimage N := eq_of_le_of_rk_le (Lin.Map.image_le_iff.1 (image_le_of_on o n)) (by simp [Lin.Map.rk_preimage, onto, excess_eq_rank_sub_rank_inf₂])
  have w : lat N ≲ s.inf fun r => ball (Θ + v) ⊔ sub (Z r ⊔ A r) := within_finsetInf_iff.2 fun _ _ => by within
  rw [← len_twist v _ _ (within_finsetInf_iff.2 fun _ _ => by within)]
  refine (len_mono (Y := (sub.onMap T).image _) (Z := (sub.onMap T).image _) ?_ ?_ (Within.rfl.relImage w)).trans (len_relImage_le _ _ _ w)
  · grw [Hom.map_inf, m, lat_le_sub N, twist_sub]
    intro y h
    obtain ⟨x, i, rfl⟩ := Lin.Map.mem_image.1 (mem_inf.1 h).1
    exact Lin.Map.mem_image.2 ⟨x, mem_inf.2 ⟨by rw [back]; simpa using (mem_inf.1 h).2, i⟩, rfl⟩
  · rw [Hom.map_finsetInf]
    refine Finset.le_inf fun r h => (Lin.Map.image_mono _ (Finset.inf_le h)).trans ?_
    rw [Lin.Map.image_sup, Hom.map_sup (twist v), twist_sub, ← Hom.map_image, Lin.Map.image_sup]
    exact sup_le_sup (by simpa only [image_eq, Hom.map_relImage, twist_sub, twist_ball, add_zero, add_comm v] using (twist (Θ + v)).mono int)
      (sub.mono (sup_le_sup (k r) (image_le_of_on o (a r))))

end

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}

theorem affine_mem_kernel {Q : Width τ} [Q.Linear] (𝒜 : Acts Q Adm L) (a c : Qbar) {ε} (z : 0 ≤ ε) :
    ∀ x ∈ 𝒜.kernel Unit 1 (a * c) ε, 𝒜.affine Unit a 0 x ∈ 𝒜.kernel Unit 1 c ε := fun x m => by
  have pw (y) : Powers (Adm (τ := τ)) y := fun _ => .pow y
  have q (y) := IsMonic.root (Q := Q) (pw y) z
  simp only [𝒜.kernel_eq (pw _) z, Acts.multiples, mem_inf, Lin.Map.mem_preimage, Lin.Sub.mem_bot] at m ⊢
  refine ⟨by simp [𝒜.polys_eq_top], .trans ?_ (show 𝒜.rem Unit (Q.root c ε) (𝒜.affine Unit a 0 (𝒜.rem Unit (Q.root (a * c) ε) x)) = 0 by simp [m.2])⟩
  rw [Acts.rem, 𝒜.oper_affine (q c).rem (pw _) (pw _), 𝒜.oper_affine (q c).rem (pw _) (pw _), 𝒜.oper_rem ((q c).rem.comp (.affine (pw _) (pw _))) (q _)]
  refine 𝒜.oper_ext fun i f => modByMonic_eq_of_dvd_sub ((q c).monic i) ?_
  rw [← sub_comp, modByMonic_eq_sub_mul_div, sub_sub_cancel, mul_comp, Width.root, Width.root, pow_comp]
  exact (pow_dvd_pow_of_dvd ⟨C a, by simp; ring⟩ _).mul_right _

theorem mul_C_eq_act {Q : Width τ} [Q.Linear] (𝒜 : Acts Q Adm L) {d} (h : Adm d) : (𝒜.mul Unit fun n => C (d n)) = 𝒜.act fun n => d n • 1 := by
  ext x; simpa [Acts.mul] using 𝒜.oper_C_mul (κ := Unit) h .id x ()

variable [Sheaves L] [Places L]

theorem powers_nat (p) (n : ℕ) : Powers (IntegralAtPrime W p) n := .of_isIntegral (isIntegral_natCast n)

theorem exists_inverse {Q : Width τ} [Q.Linear] (𝒜 : Acts Q Adm L) (p : RayPrime) {v s} (z : 0 ≤ v) (lt : v * Q.scale < s) : ∃ U, IsOper (IntegralAtPrime W p) U ∧
    𝒜.affine Unit (intEmb p.gen) 0 * 𝒜.oper Unit Unit U = 𝒜.cut Unit v * 𝒜.mul Unit fun n => C (((p : ℕ) : Qbar) ^ (Width.N τ).len s n) := by
  have short := (Width.N τ).short_len s
  have le := Width.le_len _ (Q.ratio_N (Q.ratio_len z)) lt
  generalize (Width.N τ).len s = k at *
  let U (n) (f : Qbar[X]) := C (((p : ℕ) : Qbar) ^ k n) * (f %ₘ X ^ Q.len v n).comp (C (intEmb p.gen)⁻¹ * X)
  have ne : ((p : ℕ) : Qbar) ≠ 0 := Nat.cast_ne_zero.2 p.2.ne_zero
  have u : IsOper (IntegralAtPrime W p) U := .of_monomials (fun _ => ⟨by simp [U, add_modByMonic, mul_add], by simp [U, smul_modByMonic]⟩) fun j hj => by
    rcases τ.𝒰.em fun n => j n < Q.len v n with h | h
    · refine ((Planes.IsPoly.const (powers_nat (W := W) p p (short.mono (m := fun n => k n - j n) (by simp)))).mul
        (.mul (.const (Rows.powers_div_gen hj)) (.X_pow hj))).congr ?_
      filter_upwards [h, le] with n h le
      simp only [U, cut_eq_self (p := X ^ j n) (n := Q.len v n) (by simpa), pow_sub₀ _ ne (h.le.trans le), ← inv_pow]
      simp [div_eq_mul_inv, mul_pow, mul_assoc, -inv_pow, ne]
      rw [← mul_assoc, ← mul_pow, ← map_natCast C, ← C_mul, inv_mul_cancel₀ ne]; simp
    · exact IsPoly.zero.congr (h.mono fun n h => by simp [U, (modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 (pow_dvd_pow (X : Qbar[X]) (not_lt.1 h))])
  have pw (y) : Powers (Adm (τ := τ)) y := fun _ => .pow y
  refine ⟨U, u, DFunLike.ext _ _ fun x => ?_⟩
  rw [Lin.Map.mul_apply, Lin.Map.mul_apply, Acts.cut_eq, Acts.affine, Acts.rem, Acts.mul, 𝒜.oper_oper (.affine (pw _) (pw _)) (u.mono fun _ h => h.adm),
    𝒜.oper_oper (.cut _) (.mul (.const (pw _ short))) fun _ _ => (degree_C_mul (pow_ne_zero _ ne)).le]
  · refine 𝒜.oper_ext fun n f => ?_
    simp only [U, mul_comp, C_comp, comp_assoc, X_comp, map_zero, add_zero, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (show intEmb p.gen ≠ 0 by simp [intEmb]), C_1, one_mul, comp_X]
    simp only [C_mul', smul_modByMonic]
  · intro n f; rw [degree_C_mul (pow_ne_zero _ ne)]
    simpa using (Acts.degree_affine_le (intEmb p.gen)⁻¹ 0 _).trans (degree_modByMonic_le_left (p := f) (q := X ^ Q.len v n))

variable (F : Far W) (Λ : Planes.Levels W) {l : ℝ} (pos : 0 < l)
include pos

theorem exists_rescale : ∃ T : F.K.Map Unit Unit, On Λ.sites T.graph ∧ (sub.onMap T).image (ball 0) ≤ ball 0 ∧
    (∀ c n, T.image (Grid.zeros F Λ (fun _ => l) (fun i => intEmb (F.p i).gen * c i) n) ≤ Grid.zeros F Λ (fun _ => l) c n) ∧
    ∀ v ≥ 0, ∀ s > v * l, twist s (lat (Grid.polys F Λ (fun _ => l) v)) ≤ (sub.onMap T).image (ball 0) := by
  have ex {T : F.I → _} (h : ∀ i, IsOper (IntegralAtPrime W (F.p i)) (T i)) :
      ∃ f, Converges F.limit (fun i => (Λ.frame l).oper Unit Unit (T i)) f ∧ (sub.onMap (toMap f)).image (ball 0) ≤ ball 0 := by
    have unit (T) : (Λ.frame l).oper Unit Unit T = (Λ.frame l).act (operMatrix _ _ T) := by
      ext x; simp [Acts.oper_eq_blocks, Acts.blocks, show (Finite.equivFin Unit ()).1 = 0 by simpa using (Finite.equivFin Unit ()).2]; rfl
    simp only [unit, ← opImage_eq]
    exact (exists_converges F (fun _ => Λ.frame l) (fun _ => Λ.sites_frame l) fun i => (h i).entries (k := Λ.width l) Width.Linear.short).imp fun _ =>
      .imp_right (·.trans_le (map_le_ball _ (lat_le_ball _)))
  have zero (p) : Powers (IntegralAtPrime W p) 0 := Nat.cast_zero (R := Qbar) ▸ powers_nat p 0
  have aff (i) := IsOper.affine (Rows.powers_intEmb (W := W) (p := F.p i) (F.p i).gen) (zero _)
  obtain ⟨f, hf, int⟩ := ex aff
  have := hf.hasLim
  refine ⟨toMap f, ?_, int, fun c n => Lin.Map.image_le_iff.2 fun x m => ?_, fun v z s lt => ?_⟩
  · rw [graph_toMap, hf.eq]; exact F.limit.on_lim (.of_forall fun i => Λ.sites_frame l ▸ Frame.on_oper _ ((aff i).mono fun _ h => h.adm))
  · have (c : F.I → Qbar) : HasLim fun i => (Λ.frame l).kernel Unit 1 (c i) (n : ℝ)⁻¹ := .of_on Λ.finite.countable fun _ => Λ.on_kernel
    rw [Lin.Map.mem_preimage, toMap_apply]
    refine (Converges.iff_reduces.1 hf).mapsTo (fun x m => Lin.Map.mem_preimage.1 (Lin.Map.image_le_iff.1 ?_ m)) x m
    rw [← ultralimit_image]
    exact ultralimit_mono₄ (.of_forall fun i => Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (affine_mem_kernel _ _ _ (by positivity) x m))
  choose U u eq using fun i => exists_inverse (W := W) (Λ.frame l).toActs (F.p i) z ((Λ.scale_width pos).symm ▸ lt)
  obtain ⟨g, hg, int⟩ := ex u
  obtain ⟨e, he : Converges F.limit (fun _ => (Λ.frame l).cut Unit v) e, -⟩ := ex fun i => .jet (zero _) ((Λ.width l).len v)
  have power (i) := powers_nat (W := W) (F.p i) (F.p i) ((Width.N τ).short_len s)
  obtain ⟨h, hh : Converges F.limit (fun i => (Λ.frame l).mul Unit _) h, -⟩ := ex fun i => .mul (.const (power i))
  replace eq : f * g = e * h := (hf.mul hg).unique (he.mul hh) (.of_forall eq)
  simp only [mul_C_eq_act _ (power _).adm] at hh
  have scalar := image_scalar F (fun _ => Λ.frame l) (fun _ => Λ.sites_frame l) (lt.le.trans' (by positivity)) hh
  have idem : (Λ.frame l).cut Unit v * (Λ.frame l).cut Unit v = (Λ.frame l).cut Unit v := DFunLike.ext _ _ fun x => by simpa using (Λ.frame l).cut_cut v v x
  have image (f g : Op F.K) (Y) : (sub.onMap (toMap (f * g))).image Y = (sub.onMap (toMap f)).image ((sub.onMap (toMap g)).image Y) := by
    rw [show toMap (f * g) = (toMap f).comp (toMap g) by ext; simp, Hom.onMap_comp]; ext; simp
  have fixed : e.range ≤ (toMap e - 1).ker := fun _ m => by
    obtain ⟨x, m⟩ := Op.mem_range.1 m
    simpa [sub_eq_zero, funext_iff, Unique.forall_iff, ← m] using congr($((he.mul he).unique he (.of_forall fun _ => idem)) x)
  rw [he.range_eq fun _ => idem] at fixed
  refine le_trans ?_ (Lin.Map.image_mono _ int)
  rw [← image, eq, image, ← opImage_eq h, scalar, twist_lat]
  exact fun x m => Lin.Map.mem_image.2 ⟨x, (mem_inf.1 m).2, by simpa [sub_eq_zero] using sub.mono fixed (mem_inf.1 m).1⟩

theorem len_le_row {α : Type} (D : Finset α) (t d : α → ℝ) {v Θ : ℝ} (h : ∀ a ∈ D, 0 ≤ d a ∧ d a * l < v + t a) {k : ℕ} (c : Fin k → F.I → Qbar) (n) {N}
    {A : Fin k → _} (off : On Λ.sitesᶜ N) (a : ∀ r, On Λ.sitesᶜ (A r)) :
    len ((D.sup fun a => twist (t a) (lat (Grid.polys F Λ (fun _ => l) (d a)))) ⊓ lat N)
      (Finset.univ.inf fun r => ball Θ ⊔ sub (Grid.zeros F Λ (fun _ => l) (c r) n ⊔ A r)) ≤
    len (lat N) (Finset.univ.inf fun r => ball (Θ + v) ⊔ sub (Grid.zeros F Λ (fun _ => l) (fun i => intEmb (F.p i).gen * c r i) n ⊔ A r)) := by
  obtain ⟨T, o, int, k, big⟩ := exists_rescale F Λ pos
  refine len_le_of_map o int ?_ ?_ _ (fun _ => k _ n) off a
  · have := span.mono (big 1 zero_le_one _ (lt_add_one _))
    rw [image_eq, Hom.map_relImage, span_sub] at this
    simpa [Grid.polys, Acts.polys_eq_top, Lin.Map.range, Lin.Map.image] using this
  · simpa using fun a m => big _ (h a m).1 _ (h a m).2

end RankTwoForms.Points.Levels
