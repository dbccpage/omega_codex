import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SymmetryExtension

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable {K F F' G G' E V W I : Type} [OpField K] [OpField F] [OpField F'] [OpField G] [OpField G'] [AddCommGroup E] [AddCommGroup V] [AddCommGroup W]

structure IsFree (ι : F →ₒ G) (x : AddChar E G) : Prop where
  scalar (k : E) : IsScalar (x k)
  free (S : Finset E) (a : E → F) (y : G) : letI : Consts F G := ⟨ι⟩
    .ofReal (∑ k ∈ S, ‖a k‖) ≤ Rk (span Fᵐᵒᵖ ((fun k => x k * ι (a k)) '' S)) (ideal F y) + S.card * .ofReal ‖y‖

theorem IsFree.comp {ι : F →ₒ G} {x : AddChar E G} (h : IsFree ι x) (j : F' →ₒ F) {f : V →+ E} (i : Injective f) : IsFree (ι.comp j) (x.compAddMonoidHom f) := by
  let _ : Consts F G := ⟨ι⟩
  let _ : Consts F' G := ⟨ι.comp j⟩
  refine ⟨fun _ => h.1 _, fun S a y => le_trans ?_ (add_le_add (Rk_image_le j.toRingHom (.id G) (fun _ _ => rfl) _ (Y := ideal F' y) (Y' := ideal F y) fun _ m => m) le_rfl)⟩
  simpa [image_image, i.extend_apply] using h.free (S.map ⟨f, i⟩) (extend f (j <| a ·) 0) y

section
variable [Consts K F] [Consts K G] [Consts F G] {x : AddChar E G} (h : IsCone K F x)
include h
theorem IsCone.isFree : IsFree (emb F G) x := ⟨h.scalar, h.adjoins.free⟩
theorem IsCone.exists_hom {ι : F →ₒ G'} {x' : AddChar E G'} (k : IsFree ι x') : ∃ φ : G →ₒ G', (∀ a, φ (emb F G a) = ι a) ∧ ∀ k, φ (x k) = x' k :=
  letI : Consts F G' := ⟨ι⟩; letI : Consts K G' := ⟨ι.comp (emb K F)⟩
  h.lift (.id F) (.id F) (fun _ => rfl) k.1 ⟨fun _ => rfl, k.2⟩
end

structure IsGenericChar (U : Ultrafilter I) (χ : I → E → ℚ) : Prop where
  add (φ ψ : E) : ∀ᶠ i in U, χ i (φ + ψ) = χ i φ * χ i ψ
  zero (i : I) : χ i 0 = 1
  ind {ι : Type} [Fintype ι] [DecidableEq E] (k : ι → E) (c : ι → ℚ) : (∀ᶠ i in U, ∑ j, χ i (k j) * c j = 0) → ∀ φ, ∑ j with k j = φ, c j = 0

variable (E) in
theorem exists_isGenericChar [Module ℚ E] [Countable E] : ∃ χ : ℕ → E → ℚ, IsGenericChar late χ := by
  obtain ⟨χ, add, zero, ind⟩ := exists_generic_character E
  refine ⟨χ, add, zero, fun {ι _ _} k c h φ => congrFun (ind (insert φ (.image k .univ)) (fun φ => ∑ j with k j = φ.1, c j) (h.mono fun i e => ?_)) ⟨φ, by simp⟩⟩
  rw [Finset.sum_coe_sort _ fun φ => χ i φ * ∑ j with k j = φ, c j, ← e, ← Finset.sum_fiberwise_of_maps_to (s := .univ) (t := insert φ (.image k .univ)) (g := k) (by simp)]
  exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).trans (Finset.sum_congr rfl fun j m => by rw [(Finset.mem_filter.1 m).2])

theorem IsGenericChar.prod {χ : ℕ → V → ℚ} (h : IsGenericChar late χ) {π π' : W →+ V} (inj : ∀ w w', π w = π w' → π' w = π' w' → w = w') :
    IsGenericChar iteratedPairUltrafilter fun q w => χ q.2 (π w) * χ q.1 (π' w) := by
  refine ⟨fun φ ψ => eventually_pair_iff_eventually_eventually.2 ((h.add (π' φ) (π' ψ)).mono fun n a => (h.add (π φ) (π ψ)).mono fun m b => by simp only [map_add, a, b]; ring), by simp [h.zero], fun {ι _ _} k c e w => ?_⟩
  have := Classical.decEq V
  refine .trans ?_ (h.ind (π' <| k ·) (fun j => if π (k j) = π w then c j else 0) ((eventually_pair_iff_eventually_eventually.1 e).mono fun n e => ?_) (π' w))
  · rw [← Finset.sum_filter, Finset.filter_filter]; exact Finset.sum_congr (Finset.filter_congr fun j _ => ⟨by simp +contextual, fun e => inj _ _ e.2 e.1⟩) fun _ _ => rfl
  · simpa [Finset.sum_filter] using h.ind (π <| k ·) (fun j => χ n (π' (k j)) * c j) (by simpa only [mul_assoc] using e) (π w)

theorem eventually_common {U : Ultrafilter I} [Countable I] {m : ℕ} {s : Fin m → I → F} {y : UltraPower F U} {t : ℝ} (h : ∀ b, y ∣ .mk U (s b)) (l : ‖y‖ < t) :
    ∀ᶠ i in U, ∃ z : F, ‖z‖ < t ∧ ∀ b, z ∣ s b i := by
  let _ : Consts F F := ⟨.id F⟩
  obtain ⟨y, rfl⟩ := UltraPower.mk_surjective U y
  choose q e using fun b => (UltraPower.mk_surjective U).exists.1 (h b)
  have lim := (UltraPower.tendsto_rank U y).add (tendsto_finsetSum .univ fun b _ => UltraPower.tendsto_rank U (s b - y * q b))
  refine (lim.eventually_lt_const (u := t) (by simpa [e])).mono fun i l => ?_
  have (T : Finset (Fin m)) : ∃ z : F, ‖z‖ ≤ ‖y i‖ + ∑ b ∈ T, ‖(s b - y * q b) i‖ ∧ y i ∈ ideal F z ∧ ∀ b ∈ T, s b i ∈ ideal F z := by
    induction T using Finset.induction with
    | empty => exact ⟨y i, by simp⟩
    | insert b T n ih =>
      obtain ⟨z, l, d, k⟩ := ih
      obtain ⟨w, p, p', r⟩ := exists_ideal_sup F z ((s b - y * q b) i)
      exact ⟨w, by rw [Finset.sum_insert n]; linarith, p d, (Finset.forall_mem_insert ..).2 ⟨(dvd_sub_left (Dvd.dvd.mul_right (p d) (q b i))).1 (p' dvd_rfl), fun b m => p (k b m)⟩⟩
  exact (this .univ).imp fun z h => ⟨h.1.trans_lt l, fun b => h.2.2 b (by simp)⟩

variable (F) in
theorem IsGenericChar.exists_free [Algebra ℚ F] [Countable I] {U : Ultrafilter I} {χ : I → E → ℚ} (h : IsGenericChar U χ) :
    ∃ x : AddChar E (UltraPower F U), IsFree (UltraPower.diag U) x ∧ ∀ φ, x φ = .mk U fun i => algebraMap ℚ F (χ i φ) := by
  let x : AddChar E (UltraPower F U) := ⟨fun φ => .mk U fun i => algebraMap ℚ F (χ i φ), by simp [h.zero, ← Pi.one_def], fun φ ψ => by
    rw [← map_mul]; exact (UltraPower.mk_eq_mk _).2 (tendsto_nhds_of_eventually_eq ((h.add φ ψ).mono fun _ e => by simp [e]))⟩
  let _ : Consts F (UltraPower F U) := ⟨UltraPower.diag U⟩
  refine ⟨x, ⟨fun φ => ⟨x.val_isUnit φ, fun g => (UltraPower.smul_mk ..).trans (congrArg _ (funext fun _ => (MulSemiringAction.toRingHom 𝔖 F g).map_rat_algebraMap _))⟩,
    fun S a y => free_of_generic (χ := χ) (U := U) (x := x) a (fun c e => funext fun k => ?_) fun m c t d => eventually_common fun b => (d b).trans (dvd_of_eq ?_)⟩, fun _ => rfl⟩
  · classical simpa [-Finset.univ_eq_attach, Finset.sum_filter] using h.ind Subtype.val c e k
  · rw [comb_apply, ← Finset.sum_fn, map_sum]; exact Finset.sum_congr rfl fun k _ => (map_mul (UltraPower.mk U) _ fun _ => c b k).symm

theorem IsCone.exists_values [Module ℚ V] [Countable V] [Algebra ℚ F] [Consts K F] [Consts K G] [Consts F G] [Consts K F'] [Consts K G'] [Consts F' G'] {u : AddChar V G}
    {w : AddChar W G'} (h : IsCone K F u) (k : IsCone K F' w) {y x : G →ₒ G'} {y₀ x₀ : F →ₒ F'} (ye : ∀ a, y (emb F G a) = emb F' G' (y₀ a)) (xe : ∀ a, x (emb F G a) = emb F' G' (x₀ a))
    {π π' : W →+ V} (inj : ∀ w w', π w = π w' → π' w = π' w' → w = w') (yu : ∀ v, ∃ s, y (u v) = w s ∧ π s = v ∧ π' s = 0) (xu : ∀ v, ∃ s, x (u v) = w s ∧ π s = 0 ∧ π' s = v) (c : G) :
    ∃ b : ℕ → F, Tendsto (‖b ·‖) late (𝓝 ‖c‖) ∧ ∀ z, Tendsto (fun n => ‖y z * x (emb F G (b n))‖) late (𝓝 ‖y z * x c‖) := by
  let _ := algebraAlong ℚ y₀
  obtain ⟨χ, gen⟩ := exists_isGenericChar V
  obtain ⟨p, free, pe⟩ := gen.exists_free F
  obtain ⟨j, je, ju⟩ := h.exists_hom free
  obtain ⟨q, free, qe⟩ := (gen.prod inj).exists_free F'
  obtain ⟨l, le, lu⟩ := k.exists_hom free
  have rat (f : F →ₒ F') (r) : f (algebraMap ℚ F r) = algebraMap ℚ F' r := f.toRingHom.map_rat_algebraMap r
  replace je (a) : j (emb F G a) = .mk late fun _ => a := je a
  replace le (a) : l (emb F' G' a) = .mk iteratedPairUltrafilter fun _ => a := le a
  have ly : l.comp y = (UltraPower.reindex _ tendsto_snd_pairFilter).comp ((UltraPower.map late y₀).comp j) :=
    h.ext (fun a => by simp only [OpHom.comp_apply, ye, le, je, UltraPower.map_mk, UltraPower.reindex_mk]) fun v => by
      obtain ⟨s, a, b, c⟩ := yu v; simp only [OpHom.comp_apply, a, lu, ju, pe, qe, b, c, gen.zero, mul_one, rat, UltraPower.map_mk, UltraPower.reindex_mk]
  have lx : l.comp x = (UltraPower.reindex _ tendsto_fst_pairFilter).comp ((UltraPower.map late x₀).comp j) :=
    h.ext (fun a => by simp only [OpHom.comp_apply, xe, le, je, UltraPower.map_mk, UltraPower.reindex_mk]) fun v => by
      obtain ⟨s, a, b, c⟩ := xu v; simp only [OpHom.comp_apply, a, lu, ju, pe, qe, b, c, gen.zero, one_mul, rat, UltraPower.map_mk, UltraPower.reindex_mk]
  have lim {z c a b} (e : UltraPower.mk late a = j z) (f : UltraPower.mk late b = j c) : Tendsto (fun q : ℕ × ℕ => ‖y₀ (a q.2) * x₀ (b q.1)‖) iteratedPairUltrafilter (𝓝 ‖y z * x c‖) := by
    have s := DFunLike.congr_fun ly z; have t := DFunLike.congr_fun lx c
    simp only [OpHom.comp_apply, ← e, ← f, UltraPower.map_mk, UltraPower.reindex_mk] at s t
    rw [← show ‖l (y z * x c)‖ = _ from norm_hom l.toRingHom _, map_mul, s, t, ← map_mul]; exact UltraPower.tendsto_rank iteratedPairUltrafilter _
  obtain ⟨b, f⟩ := UltraPower.mk_surjective late (j c)
  refine ⟨b, by simpa [f] using UltraPower.tendsto_rank late b, fun z => (closed_nhds_basis _).tendsto_right_iff.2 fun S ⟨m, closed⟩ => ?_⟩
  obtain ⟨a, e⟩ := UltraPower.mk_surjective late (j z)
  refine (eventually_pair_iff_eventually_eventually.1 ((lim e f).eventually_mem m)).mono fun n h => closed.mem_of_tendsto (lim e (je (b n)).symm) (tendsto_snd_pairFilter.eventually h)

end FormsAsCovers.Blur.True
