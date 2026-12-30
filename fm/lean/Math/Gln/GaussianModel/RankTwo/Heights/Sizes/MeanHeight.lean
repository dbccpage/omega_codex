import Gln.GaussianModel.RankTwo.Heights.Basic
import Gln.GaussianModel.RankTwo.Heights.Sizes.Formula
import Gln.GaussianModel.RankTwo.Heights.Sizes.KernelOrdering
import Gln.GaussianModel.RankTwo.Heights.Sizes.TiltedHeights

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Points Filter Topology

variable {I ι κ : Type} [Finite ι] [Finite κ] (𝒰 : Ultrafilter I) (L : Lin) {Ω E : Lin} [World L] [Tensor Ω] [Complete Ω] [Tensor E]
  (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E)

structure Small where
  t : I → ℝ
  emb : SitedFieldEmbedding E (FieldUltrapower 𝒰 L)
  Q : Sample S (emb.comp j)
  w : Weight Q.P
  isMean : w.IsMean
  type : TendsToType w.ae (fun _ => (Fun.const (FieldUltrapower 𝒰 L)).invOn) Q.value fun m => fnOver S (emb.comp j) (S.member m)

attribute [instance] Small.isMean

namespace Small
variable {𝒰 L S j} (σ : Small 𝒰 L S j) {X Y : (Fun E).Sub ι} {B B' : σ.Q.P → (FieldUltrapower 𝒰 L).Sub ι} {H H' b : ℝ} {T : Set Site} {N : E.Sub ι}

abbrev Track (X : (Fun (FieldUltrapower 𝒰 L)).Sub ι) (B : σ.Q.P → (FieldUltrapower 𝒰 L).Sub ι) : Prop :=
  Tracks σ.w.ae (fun _ => (Fun.const (FieldUltrapower 𝒰 L)).invOn) σ.Q.value (fun m => fnOver S (σ.emb.comp j) (S.member m)) B X

abbrev Values (X : (Fun E).Sub ι) (B : σ.Q.P → (FieldUltrapower 𝒰 L).Sub ι) : Prop := σ.Track (Fun.map σ.emb X) B

def Neutral (X : E.Sub ι) : Prop := ∃ Z, GaussianFoundations.Neutral Z ∧ udiag 𝒰 L Z = σ.emb X

theorem values_const (X : E.Sub ι) : σ.Values (Fun.const E X) fun _ => σ.emb X := by
  simpa only [Values, map_const, SitedFieldEmbedding.invOn_apply] using (Tracks.const ((Fun.const _).range_self (σ.emb X)) : σ.Track _ _)

theorem mean_excess_of_track {X Y} (x : σ.Track X B) (y : σ.Track Y B') : (σ.w fun z => exc (B z) (B' z)) = exc X Y := by
  simpa using σ.w.eq_of_tendsto (σ.type.tendsto_excess x y)

theorem mean_le_add (x : σ.Values X B) (y : σ.Values Y B') (b) :
    (σ.w fun z => ultralimitTilt σ.t b (B z)) ≤ (σ.w fun z => ultralimitTilt σ.t b (B' z)) + 2 * |b| * dist X Y := by
  simpa [σ.w.eq_of_tendsto (σ.type.tendsto_dist x y)] using σ.w.mono fun z => ultralimitTilt_le_add σ.t b (B z) (B' z)

variable [Complete E] [IsRich E]

structure Sized (H : ℝ) (X : (Fun E).Sub ι) : Prop where
  field : (surface S j).field X
  le {B : _} {b : ℝ} : σ.Values X B → 0 ≤ b → (σ.w fun z => ultralimitTilt σ.t b (B z)) ≤ H

theorem exists_values (x : (surface S j).field X) : ∃ B, σ.Values X B := σ.type.exists_values (map_mem x _)

theorem exists_values_on (x : (surface S j).field X) (l : X ≤ Fun.const E N) (o : On T X) (n : On T N) :
    ∃ B, σ.Values X B ∧ ∀ z, On T (B z) ∧ B z ≤ σ.emb N := by
  obtain ⟨B, b⟩ := σ.exists_values x
  obtain ⟨U, u, c, o⟩ := On.exists_countable o
  have (m : _) : HasLim (σ.Q.value · m) := .of_on S.countable (σ.Q.on_value · m)
  obtain ⟨B, b, o⟩ := σ.type.exists_values_on b c ((Fun.map _).on o)
  refine ⟨(B · ⊓ σ.emb N), ?_, fun z => ⟨Class.inf _ (On.mono (o z) u) (σ.emb.on n), inf_le_right⟩⟩
  simpa only [inf_eq_left.2 ((Fun.map σ.emb).mono l)] using b.inf (σ.values_const N)

variable {σ}

namespace Sized

theorem of_values (x : (surface S j).field X) (v : σ.Values X B) (h : ∀ b ≥ 0, (σ.w fun z => ultralimitTilt σ.t b (B z)) ≤ H) : σ.Sized H X :=
  ⟨x, fun u p => (σ.mean_le_add u v _).trans (by simpa using h _ p)⟩

theorem const_iff : σ.Sized H (Fun.const E N) ↔ ∀ b ≥ 0, ultralimitTilt σ.t b (σ.emb N) ≤ H :=
  ⟨fun h _ p => by simpa using h.le (σ.values_const N) p, fun h => of_values (const_mem_field ..) (σ.values_const N) (by simpa)⟩

theorem of_neutral : σ.Neutral N → σ.Sized 0 (Fun.const E N) | ⟨_, n, e⟩ => const_iff.2 fun _ _ => e ▸ (ultralimitTilt_neutral _ _ n).le

variable (h : σ.Sized H X)
include h

theorem nonneg : 0 ≤ H := let ⟨_, v⟩ := σ.exists_values h.field; (σ.w.nonneg fun _ => ultralimitTilt_nonneg ..).trans (h.le v le_rfl)

theorem mono (l : H ≤ H') : σ.Sized H' X := ⟨h.field, fun v p => (h.le v p).trans l⟩

theorem inf (k : σ.Sized H' Y) : σ.Sized (H + H') (X ⊓ Y) := by
  obtain ⟨⟨A, u⟩, B, v⟩ := And.intro (σ.exists_values h.field) (σ.exists_values k.field)
  refine of_values (Class.inf _ h.field k.field) (by simpa [Values] using u.inf v) fun b p => le_trans ?_ (add_le_add (h.le u p) (k.le v p))
  rw [← σ.w.map_add]
  exact σ.w.mono fun z => (le_add_of_nonneg_left (ultralimitTilt_nonneg ..)).trans (ultralimitTilt_sup_add_inf ..)

theorem map (f : Mat ι κ) : σ.Sized H (X.map f) := let ⟨B, v⟩ := σ.exists_values h.field
  of_values (B := fun z => (B z).map f) (Class.map _ h.field) (by simpa [Values] using v.map f) fun _ p => (σ.w.mono fun _ => ultralimitTilt_map_le ..).trans (h.le v p)

theorem comap (f : Mat κ ι) : σ.Sized H (X.comap f) := let ⟨B, v⟩ := σ.exists_values h.field
  of_values (B := fun z => (B z).comap f) (Class.comap _ h.field) (by simpa [Values] using v.comap f) fun _ p => (σ.w.mono fun _ => ultralimitTilt_comap_le ..).trans (h.le v p)

protected theorem perm (g) : σ.Sized H (perm g X) := let ⟨B, v⟩ := σ.exists_values h.field
  of_values (B := fun z => perm g (B z)) (SubField.perm_mem _ _ h.field) (by simpa [Values] using v.copy g) fun _ p => by simpa using h.le v p

theorem exists_tendsto (v : σ.Values X B) : ∃ c ≤ H, Tendsto (fun b => σ.w fun z => ultralimitTilt σ.t b (B z)) atTop (𝓝 c) := by
  have k b := h.le v (le_max_right b 0)
  have m : Monotone fun b => σ.w fun z => ultralimitTilt σ.t (max b 0) (B z) := fun _ _ l => σ.w.mono fun z => ultralimitTilt_mono σ.t (B z) (le_max_right ..) (max_le_max_right _ l)
  exact ⟨_, ciSup_le k, (tendsto_atTop_ciSup m ⟨H, Set.forall_mem_range.2 k⟩).congr' ((eventually_ge_atTop 0).mono fun b p => by simp only [max_eq_left p])⟩

theorem mul {N' : E.Sub κ} {X'} (k : σ.Sized H' X') (n : σ.Neutral N) (n' : σ.Neutral N') (l : X ≤ Fun.const E N) (l' : X' ≤ Fun.const E N')
    (o : On T N) (a : On T X) (o' : On Tᶜ N') (a' : On Tᶜ X') :
    σ.Sized ((rk N' - rk X') * H + (rk N - rk X) * H') (X.tens (Fun.const E N') ⊔ (Fun.const E N).tens X') := by
  obtain ⟨⟨A, u, x⟩, B, v, y⟩ := And.intro (σ.exists_values_on h.field l a o) (σ.exists_values_on k.field l' a' o')
  obtain ⟨⟨Z, n, e⟩, Z', n', e'⟩ := And.intro n n'
  obtain ⟨⟨c, lc, t⟩, c', lc', t'⟩ := And.intro (h.exists_tendsto u) (k.exists_tendsto v)
  have tens {X : (Fun E).Sub ι} {Y : (Fun E).Sub κ} {A B} (u : σ.Values X A) (v : σ.Values Y B) :
      σ.Track ((Fun.map σ.emb X).tens (Fun.map σ.emb Y)) fun z => (A z).tens (B z) :=
    .inf (.finsetInf (fun _ => u.comap _) _) (.finsetInf (fun _ => v.comap _) _)
  have rank {ι : Type} [Finite ι] {X : (Fun E).Sub ι} {A} (u : σ.Values X A) (r) {f} (d : Bdd f) : (σ.w fun z => (r - rk (A z)) * f z) = (r - rk X) * σ.w f := by
    have ⟨C, k⟩ := d
    have := σ.w.eq_of_tendsto ((tendsto_sub_nhds_zero_iff.2 (σ.type.tendsto_rk u)).zero_mul_isBoundedUnder_le (g := f) (isBoundedUnder_of ⟨C, k⟩))
    simp [sub_mul] at this ⊢; linarith
  refine of_values (Class.sup _ (Class.tens _ h.field (const_mem_field ..)) (Class.tens _ (const_mem_field ..) k.field))
    (B := fun z => (A z).tens (σ.emb N') ⊔ (σ.emb N).tens (B z))
    (by simpa [Values, Lin.Sub.tens] using (tens u (σ.values_const N')).sup (tens (σ.values_const N) v)) fun b p => ?_
  have two := tendsto_id.atTop_mul_const (two_pos (α := ℝ))
  refine (ge_of_tendsto ((((t.comp two).const_mul (rk Z' - rk X')).add ((t'.comp two).const_mul (rk Z - rk X))).add
    ((((t.comp two).sub t).const_mul (3 * Nat.card κ : ℝ)).add (((t'.comp two).sub t').const_mul (3 * Nat.card ι : ℝ)))) ?_).trans ?_
  · filter_upwards [eventually_ge_atTop b] with c q
    rw [← e] at x; rw [← e'] at y
    simpa (disch := fun_prop) only [Weight.map_add, rank u, rank v, Weight.const_mul, Weight.map_sub, e, e', Function.comp_apply, id] using σ.w.mono fun z =>
      (ultralimitTilt_mono σ.t _ p q).trans (ultralimitTilt_mul_le σ.t (p.trans q) n n' (x z).2 (y z).2 (by simpa [← e] using σ.emb.on o) (x z).1 (by simpa [← e'] using σ.emb.on o') (y z).1)
  have := rk_mono l; have := rk_mono l'
  apply_fun rk at e e'
  simp at e e' ‹rk X ≤ _› this
  rw [e, e']; nlinarith

end Sized

variable [IsRich L] {J : ℝ → E.Sub ι}

omit [World L] [IsRich L] in
theorem isMinimiser_map {K : Lin} [Tensor K] [Complete K] [IsRich K] (f : SitedFieldEmbedding E K) {Λ J} (x : (surface S j).field X)
    (h : IsMinimiser (surface S j).const Λ (Fun.const E N) X (Fun.const E J)) :
    IsMinimiser (Fun.const K).range Λ (Fun.const K (f N)) (Fun.map f X) (Fun.const K (f J)) := by
  obtain ⟨c, e⟩ := S.surf.along (f := j) f rfl
  have := (c.rawHull h.source x h.nonneg).trans h.eq
  rw [e, Surf.const_eq] at this
  refine ⟨h.nonneg, SitedFieldEmbedding.range_self .., SitedFieldEmbedding.range_self .., by simpa using h.le, ?_⟩
  simp only [← map_const, Emb.excess_hom_eq] at this ⊢; exact this

open Sorting in
theorem Sized.exists_sorted (h : σ.Sized H X) (l : X ≤ Fun.const E N) (m : ∀ Λ ≥ 0, IsMinimiser (surface S j).const Λ (Fun.const E N) X (Fun.const E (J Λ))) :
    ∃ a : ℕ → ℕ → ℝ, (∀ n r, 0 ≤ a n r) ∧ (∀ n, ∑ r ∈ .range n, a n r ≤ n) ∧ ∀ x ∈ Set.Ioo 0 1, ContinuousAt J (1 - x)⁻¹ →
      ∀ c, (∃ᶠ n : ℕ in atTop, a n ⌊x * n⌋₊ ≤ c) → σ.Sized (c * H) (Fun.const E (J (1 - x)⁻¹)) := by
  obtain ⟨B, v, le⟩ := σ.exists_values_on h.field l (on_univ _) (on_univ _)
  let u n r (b : ℝ) := lists σ.w n fun l => ultralimitTilt σ.t (max b 0) (chain B l (r + 1))
  have pos n r b : 0 ≤ u n r b := Weight.nonneg _ fun _ => ultralimitTilt_nonneg ..
  have sum n k b : ∑ r ∈ .range k, u n r b ≤ n * H := (sum_mean_le σ.w B _ (ultralimitTilt_sup_add_inf σ.t _) (ultralimitTilt_nonneg _ _) (bdd_ultralimitTilt _ _ id) (ultralimitTilt_bot ..) n k).trans
    (mul_le_mul_of_nonneg_left (h.le v (le_max_right ..)) n.cast_nonneg)
  have one n r b : u n r b ≤ n * H := (Finset.single_le_sum (fun k _ => pos n k b) (Finset.self_mem_range_succ r)).trans (sum ..)
  have bdd n r : BddAbove (.range (u n r)) := ⟨_, Set.forall_mem_range.2 (one n r)⟩
  refine ⟨fun n r => iSup (u n r) / H, fun n r => div_nonneg (Real.iSup_nonneg (pos n r)) h.nonneg, fun n => ?_, fun x o k c f => const_iff.2 fun b p => ?_⟩
  · rw [← Finset.sum_div]
    exact div_le_of_le_mul₀ h.nonneg n.cast_nonneg (le_of_tendsto' (tendsto_finsetSum _ fun r _ =>
      tendsto_atTop_ciSup (fun _ _ l => Weight.mono _ fun _ => ultralimitTilt_mono _ _ (le_max_right ..) (max_le_max_right _ l)) (bdd n r)) (sum n n))
  replace m s (o : s ∈ Set.Ioo (0 : ℝ) 1) := isMinimiser_map σ.emb h.field (m _ (inv_pos.2 (sub_pos.2 o.2)).le)
  have mean (Y Z : (FieldUltrapower 𝒰 L).Sub ι) : (σ.w fun z => exc Y (B z ⊔ Z)) = exc (Fun.const _ Y) (Fun.map σ.emb X ⊔ Fun.const _ Z) := by
    simpa only [SitedFieldEmbedding.invOn_apply] using σ.mean_excess_of_track (.const ((Fun.const _).range_self Y)) (v.sup (.const ((Fun.const _).range_self Z)))
  have t := Sorting.tendsto_dist (w := σ.w) (J := fun s => σ.emb (J (1 - s)⁻¹)) (le · |>.2) (fun s o Y l => ?_) (fun s o Y => ?_) o
    (σ.emb.continuous.continuousAt.comp (k.comp (f := fun s => (1 - s)⁻¹) (.inv₀ (by fun_prop) (sub_pos.2 o.2).ne')))
  · refine (ge_of_tendsto_of_frequently ((t.const_mul (2 * |b|)).const_add (c * H)) (f.mono fun n f => ?_)).trans (by simp)
    have : u n ⌊x * n⌋₊ b ≤ c * H := by
      obtain rfl | z := h.nonneg.eq_or_lt
      exacts [by simpa using one n _ b, (le_ciSup (bdd ..) b).trans ((div_le_iff₀ z).1 f)]
    have k := (lists σ.w n).const_le fun l => ultralimitTilt_le_add σ.t b (σ.emb (J (1 - x)⁻¹)) (chain B l (⌊x * n⌋₊ + 1))
    simp only [u, max_eq_left p, Weight.map_add, Weight.const_mul] at this k; linarith
  · rw [mean, ← le_inv_mul_iff₀ (sub_pos.2 o.2)]
    simpa using (m s o).exc_le_mul_exc_sup ((Fun.const _).range_self Y) ((Fun.const _).mono l)
  · rw [mean, ← inv_mul_le_iff₀ (sub_pos.2 o.2)]
    simpa using (m s o).mul_exc_sup_le_exc ((Fun.const _).range_self Y)

theorem minimiser_near {σ : Fin 2 → Small 𝒰 L S j} {H : Fin 2 → ℝ} {Λ q} (n : ∀ i, (σ i).Neutral N) (l : X ≤ Fun.const E N) (h : ∀ i, (σ i).Sized (H i) X)
    (p : 0 < Λ) (q0 : 0 < q) (q1 : q ≤ 1) :
    ∃ Λ' ∈ Set.Icc Λ ((1 + q) * Λ), ∀ i, (σ i).Sized (9 * Λ * H i / q) (minimiser (surface S j).const Λ' (Fun.const E N) X) := by
  have c := const_mem S j N
  obtain o | o := le_or_gt Λ 1
  · refine ⟨Λ, ⟨le_rfl, by nlinarith⟩, fun i => ?_⟩
    have := (h i).nonneg
    rw [minimiser_of_le_one c p.le o]; exact (Sized.of_neutral (n i)).mono (by positivity)
  have (x : ℝ) : ∃ J, Fun.const E J = minimiser (surface S j).const (max x 0) (Fun.const E N) X :=
    ((surface_const S j).le (isMinimiser c (le_max_right x 0) X).mem).imp fun _ => And.right
  choose J e using this
  have anti : Antitone J := fun x y l => by simpa [← e] using minimiser_mono (A := X) c c (le_max_right x 0) (max_le_max_right 0 l) le_rfl le_rfl
  choose a pos sum key using fun i => (h i).exists_sorted (J := J) l fun x z => by rw [e, max_eq_left z]; exact isMinimiser c z X
  have lo := sub_pos.2 (inv_lt_one_of_one_lt₀ o)
  have hi : 0 < ((1 + q) * Λ)⁻¹ := by positivity
  obtain ⟨x, ⟨m, k⟩, f⟩ := Sorting.exists_frequently (a := fun n r => ∑ i, a i n r) (M := 2) (c := 9 * Λ / q) (fun _ _ => Finset.sum_nonneg fun _ _ => pos ..)
    (fun n => by rw [Finset.sum_comm, Fin.sum_univ_two]; linarith [sum 0 n, sum 1 n])
    ((Antitone.countable_not_continuousAt fun _ _ l => rk_mono (anti l)).preimage (inv_injective.comp (sub_right_injective (b := (1 : ℝ))))) lo.le
    (sub_le_self 1 hi.le) (by positivity) (lt_of_lt_of_eq (b := 9 / (1 + q)) ((lt_div_iff₀ (by positivity)).2 (by linarith)) (by field))
  have z : 0 < 1 - x := by linarith [m.2]
  refine ⟨(1 - x)⁻¹, ⟨(le_inv_comm₀ p z).2 (by linarith [m.1]), (inv_le_comm₀ z (by positivity)).2 (by linarith [m.2])⟩, fun i => ?_⟩
  rw [← max_eq_left (inv_pos.2 z).le, ← e, mul_div_right_comm]
  refine key i x ⟨lo.trans m.1, sub_pos.1 z⟩ ?_ _ (f.mono fun n => le_trans (Finset.single_le_sum (fun i _ => pos i ..) (Finset.mem_univ i)))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) (tendsto_iff_dist_tendsto_zero.1 (not_not.1 k)))
  obtain l | l := le_total y (1 - x)⁻¹
  · rw [dist_comm, dist_of_le (anti l)]; exact le_abs_self _
  · rw [dist_of_le (anti l), dist_comm]; exact le_abs_self _

end Small
end RankTwoForms.Heights
