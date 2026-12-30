import Gln.GaussianModel.QuaternionForms.Disc.Comparison.RowFiniteMatrices
import Gln.GaussianModel.QuaternionForms.Statement.Discs
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Defs

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Function Filter MulOpposite
open Set hiding antidiagonal mem_antidiagonal
open Submodule (span)
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)
open scoped PowerSeries Pointwise

variable {R F : Type} [Ring R] [VField F] {N : ℕ} {s : ℝ}

def exchange : Module.End Rᵐᵒᵖ (ℕ → ℕ → R) := ⟨⟨flip, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def on₂ : Row R →+* Module.End Rᵐᵒᵖ (ℕ → ℕ → R) := ⟨⟨⟨fun f => f.lin.compLeft ℕ, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

def on₁ : Row R →+* Module.End Rᵐᵒᵖ (ℕ → ℕ → R) := ⟨⟨⟨fun f => exchange * on₂ f * exchange, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

def convolve (u : ℕ → Row R) : Module.End Rᵐᵒᵖ (ℕ → ℕ → R) := .pi fun m => ∑ p ∈ antidiagonal m, (u p.1).lin ∘ₗ .proj p.2

section
variable (f : Row R) {Φ : ℕ → ℕ → R} {m n : ℕ}

theorem on₂_apply : on₂ f Φ m = f (Φ m) := rfl
theorem on₁_apply : on₁ f Φ m n = f (Φ · n) m := rfl
theorem convolve_apply (u) : convolve u Φ m = ∑ p ∈ antidiagonal m, u p.1 (Φ p.2) := by simp [convolve]

theorem Row.apply_const_mul {a : R} (h : ∀ m n, Commute (f.entry m n) a) (φ : ℕ → R) : f (a • φ) = a • f φ := funext fun m => by
  obtain ⟨N, e⟩ := (f.eventually_sum m).exists
  simp [e, Finset.mul_sum, (h _ _).left_comm]

end

theorem on₁_on₂ {R : Type} [NRing R] {f g : Row R} (h : f ⫫ g) (Φ) : on₁ f (on₂ g Φ) = on₂ g (on₁ f Φ) := funext₂ fun m n => by
  obtain ⟨N, a, b⟩ := ((f.eventually_sum m).and (g.eventually_sum n)).exists
  simp only [on₁_apply, on₂_apply, a, b, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [(Row.entry_apart (Row.entry_apart h.symm).symm).comm.left_comm]

variable {X Y Z : Set (ℕ → ℕ → 𝒪 F)} {Φ : ℕ → ℕ → 𝒪 F} {L L' : Module.End (𝒪 F)ᵐᵒᵖ (ℕ → ℕ → 𝒪 F)}

def high (s : ℝ) : RIdeal (𝒪 F) :=
  .mk' {a | s ≤ v (a : F)} (by simp) (fun _ h _ k => le_v_add h k) fun _ h b => le_trans h (v_le_mul_right b.v_nonneg _)

theorem mul_mem_high (a : 𝒪 F) {b} (h : b ∈ high s) : a * b ∈ high s := le_trans h (v_le_mul_left a.v_nonneg _)

def level (N : ℕ) (s : ℝ) : Submodule (𝒪 F)ᵐᵒᵖ (ℕ → ℕ → 𝒪 F) := .pi (Iio N) fun _ => .pi (Iio N) fun _ => high s

theorem mem_level : Φ ∈ level N s ↔ ∀ m < N, ∀ n < N, Φ m n ∈ high s := .rfl

def hull (Y : Set (ℕ → ℕ → 𝒪 F)) : Submodule (𝒪 F)ᵐᵒᵖ (ℕ → ℕ → 𝒪 F) := ⨅ (N) (s), Len.closure (span _ Y ⊔ level N s)

theorem included_def : X ⊑ Y ↔ ∀ N s, Len (span (𝒪 F)ᵐᵒᵖ X) (span _ Y ⊔ level N s) = 0 :=
  forall₂_congr fun N s => by rw [Submodule.span_union, ← (level N s).span_eq]; rfl

theorem included_iff : X ⊑ Y ↔ ∀ Φ ∈ X, Φ ∈ hull Y := by
  refine Iff.trans ?_ (Submodule.span_le (p := hull Y))
  simp only [included_def, hull, le_iInf_iff, Gauge.le_closure_iff]

theorem mem_hull : Φ ∈ hull Y ↔ ∀ N s, Len ((𝒪 F)ᵐᵒᵖ ∙ Φ) (span _ Y ⊔ level N s) = 0 := by simp [← included_def, included_iff]

theorem subset_hull (h : Φ ∈ Y) : Φ ∈ hull Y := mem_hull.2 fun _ _ => Len.eq_zero (le_sup_of_le_left (Submodule.span_mono (by simpa)))

theorem Included.mem (h : X ⊑ Y) (m : Φ ∈ hull X) : Φ ∈ hull Y := mem_hull.2 fun N s => Len.zero_trans (mem_hull.1 m N s)
  (by rw [← Gauge.le_closure_iff, sup_le_iff, Gauge.le_closure_iff, Gauge.le_closure_iff]; exact ⟨included_def.1 h N s, Len.eq_zero le_sup_right⟩)

theorem Included.smul (h : X ⊑ Y) (g : 𝔖) : g • X ⊑ g • Y := included_iff.2 <| forall_mem_image.2 fun Φ m => mem_hull.2 fun N s => by
  let f : (ℕ → ℕ → 𝒪 F) →ₛₗ[(MulSemiringAction.toRingHom 𝔖 (𝒪 F) g).op] ℕ → ℕ → 𝒪 F := ⟨⟨(g • ·), smul_add g⟩, fun _ _ => by ext; simp⟩
  have l : span _ Y ⊔ level N s ≤ (span _ (g • Y) ⊔ level N s).comap f := sup_le
    (Submodule.span_le.2 fun _ m => Submodule.mem_sup_left (Submodule.subset_span (smul_mem_smul_set m)))
    fun Φ h => Submodule.mem_sup_right (mem_level.2 fun m a n b => le_trans (mem_level.1 h m a n b) (v_smul g _).ge)
  refine le_zero_iff.1 (le_trans ?_ (mem_hull.1 (included_iff.1 h Φ m) N s).le)
  simp only [Len_span]
  exact le_iInf₂ fun a m => iInf₂_le_of_le (g • a) (by have := Submodule.mem_comap.1 (l m); rwa [f.map_smulₛₗ] at this) (by simp)

def Steady (L : Module.End (𝒪 F)ᵐᵒᵖ (ℕ → ℕ → 𝒪 F)) : Prop := ∀ N s, ∃ M, ∀ Φ ∈ level M s, L Φ ∈ level N s

theorem Steady.mul (h : Steady L) (k : Steady L') : Steady (L * L') := fun N s => let ⟨M, h⟩ := h N s; (k M s).imp fun _ k Φ m => h _ (k Φ m)
theorem steady_exchange : Steady (exchange (R := 𝒪 F)) := fun N _ => ⟨N, fun _ h m a n b => h n b m a⟩

theorem Row.eventually_high (f : Row (𝒪 F)) (n s) : ∀ᶠ M in atTop, ∀ φ : ℕ → 𝒪 F, (∀ l < M, φ l ∈ high s) → f φ n ∈ high s :=
  (f.eventually_sum n).mono fun _ e φ h => e φ ▸ sum_mem fun l m => mul_mem_high _ (h l (Finset.mem_range.1 m))

theorem steady_of (h : ∀ s m n, ∀ᶠ M in atTop, ∀ Φ ∈ level M s, L Φ m n ∈ high s) : Steady L := fun N s =>
  ((finite_Iio N).eventually_all.2 fun m _ => (finite_Iio N).eventually_all.2 fun n _ => h s m n).exists.imp fun _ h Φ l m a n b => h m a n b Φ l

theorem steady_on₂ (f : Row (𝒪 F)) : Steady (on₂ f) := steady_of fun s m n => by
  filter_upwards [f.eventually_high n s, eventually_gt_atTop m] with M h l Φ k using h _ (k m l)

theorem steady_on₁ (f : Row (𝒪 F)) : Steady (on₁ f) := (steady_exchange.mul (steady_on₂ f)).mul steady_exchange

theorem steady_convolve (u : ℕ → Row (𝒪 F)) : Steady (convolve u) := steady_of fun s m n => by
  filter_upwards [(antidiagonal m).eventually_all.2 fun p _ => (u p.1).eventually_high n s, eventually_gt_atTop m] with M h l Φ k
  rw [convolve_apply, Finset.sum_apply]
  exact sum_mem fun p a => h p a _ (k _ ((Finset.HasAntidiagonal.antidiagonal.snd_le a).trans_lt l))

theorem Steady.mem (c : Steady L) (h : ∀ Φ ∈ X, L Φ ∈ hull Y) (m : Φ ∈ hull X) : L Φ ∈ hull Y := by
  refine (included_iff.2 (forall_mem_image.2 h)).mem (mem_hull.2 fun N s => ?_)
  obtain ⟨M, l⟩ := c N s
  refine le_zero_iff.1 (((Len.mono ?_ ?_).trans (Len.map_le L _ _)).trans (mem_hull.1 m M s).le)
  · simp [Submodule.map_span]
  · rw [Submodule.map_sup, Submodule.map_span]; exact sup_le_sup_left (Submodule.map_le_iff_le_comap.2 l) _

theorem Steady.range_mem (c : Steady L) (h : ∀ m n, L (Pi.single m (unit n)) ∈ Y) (Φ) : L Φ ∈ hull Y := by
  refine c.mem (X := {Φ | L Φ ∈ Y}) (fun Φ m => subset_hull (Φ := L Φ) m) (mem_hull.2 fun N s => Len.eq_zero ((Submodule.span_singleton_le_iff_mem ..).2 ?_))
  rw [← add_sub_cancel (∑ m ∈ .range N, ∑ n ∈ .range N, op (Φ m n) • (Pi.single m (unit n) : ℕ → ℕ → 𝒪 F)) Φ]
  refine Submodule.add_mem_sup (sum_mem fun m _ => sum_mem fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span (h m n))) ?_
  exact mem_level.2 fun m a n b => by simp [Pi.single_apply, ite_apply, unit_apply, a, b]

open MvPowerSeries in
def ser₂ (i j : Fin 2) : (ℕ → ℕ → R) →ₛₗ[(C : R →+* MvPowerSeries (Fin 2) R).op] MvPowerSeries (Fin 2) R :=
  ⟨⟨fun Φ d => Φ (d i) (d j), fun _ _ => rfl⟩, fun a Φ => ext fun d => (coeff_mul_C d (fun d => Φ (d i) (d j)) a.unop).symm⟩

def vecs₂ (i j : Fin 2) (I : RIdeal (MvPowerSeries (Fin 2) R)) : Submodule Rᵐᵒᵖ (ℕ → ℕ → R) := I.comap (ser₂ i j)

section
open MvPowerSeries
variable {i j : Fin 2} (h : i ≠ j) {Φ Ψ : ℕ → ℕ → R} {I J : RIdeal (MvPowerSeries (Fin 2) R)}

@[simp] theorem coeff_ser₂ (d) : coeff d (ser₂ i j Φ) = Φ (d i) (d j) := rfl
theorem mem_vecs₂ : Φ ∈ vecs₂ i j I ↔ ser₂ i j Φ ∈ I := .rfl

include h

theorem single_add_single (d : Fin 2 →₀ ℕ) : .single i (d i) + .single j (d j) = d := by
  ext l; obtain rfl | rfl : l = i ∨ l = j := by omega
  all_goals simp [h, h.symm]

theorem ser₂_bijective : Bijective (ser₂ (R := R) i j) := bijective_iff_has_inverse.2
  ⟨fun f m n => coeff (.single i m + .single j n) f, fun _ => by simp [h, h.symm], fun _ => by ext; simp [single_add_single h]⟩

theorem ser₂_mul : ser₂ i j Φ * ser₂ i j Ψ = ser₂ i j (convolve (fun m => toeplitzHom (ser (Φ m))) Ψ) := by
  ext d
  simp only [coeff_mul, coeff_ser₂, convolve_apply, Finset.sum_apply, toeplitzHom_apply, PowerSeries.coeff_mul, coeff_ser, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => ((p.1 i, p.2 i), p.1 j, p.2 j)) (fun p => (.single i p.1.1 + .single j p.2.1, .single i p.1.2 + .single j p.2.2))
    (fun p m => ?_) (fun p m => ?_) (by simp [single_add_single h]) (by simp [h, h.symm]) fun _ _ => rfl
  · simp [← mem_antidiagonal.1 m]
  · simp only [Finset.mem_product, mem_antidiagonal] at m ⊢
    rw [← single_add_single h d, ← m.1, ← m.2, add_add_add_comm]; simp

theorem vecs₂_sup : vecs₂ i j (I ⊔ J) = vecs₂ i j I ⊔ vecs₂ i j J := by
  ext; simp only [mem_vecs₂, Submodule.mem_sup, (ser₂_bijective (R := R) h).2.exists, ← map_add, (ser₂_bijective h).1.eq_iff]

theorem mem_vecs₂_img {Q} : Q ∈ vecs₂ i j (img (ser₂ i j Φ)) ↔ ∃ Ψ, Q = convolve (fun m => toeplitzHom (ser (Φ m))) Ψ := by
  simp only [mem_vecs₂, mem_img, dvd_def, (ser₂_bijective (R := R) h).2.exists, ser₂_mul h, (ser₂_bijective h).1.eq_iff]

theorem subst_eq_ser₂ {A : Type} [Ring A] (φ : A →ₙ+* MvPowerSeries (Fin 2) R) (ρ : A → R⟦X⟧) (e : ∀ a, φ a = Series.inVar j (ρ a)) (f : A⟦X⟧) :
    Series.subst φ (.punit i) f = ser₂ i j fun m => ser.symm (ρ (PowerSeries.coeff m f)) := by
  have b (m : Unit →₀ ℕ) : m.embDomain (.punit i) = .single i (m ()) := by rw [m.unique_single, Finsupp.embDomain_single]; simp; rfl
  ext d
  rw [Series.coeff_subst, Finset.sum_eq_single_of_mem (.single () (d i)) (by simp [-Finsupp.embDomain_single, b])]
  · rw [b, Finsupp.single_eq_same, e, tsub_eq_of_eq_add_rev (single_add_single h d).symm, Series.coeff_inVar]; rfl
  · intro m l n
    have l : m () ≤ d i := by simpa [b] using l
    have n : m () ≠ d i := fun e => n (by ext; simpa)
    rw [e, Series.coeff_inVar_eq_zero h]; simp [b]; omega

theorem vecs₂_level : vecs₂ i j (deep s ⊔ ⨆ l, img (.X l ^ N)) = level (F := F) N s := by
  have e : ⨆ l, img (.X l ^ N : MvPowerSeries (Fin 2) (𝒪 F)) = img (.X i ^ N) ⊔ img (.X j ^ N) := eq_of_forall_ge_iff fun _ => by
    rw [iSup_le_iff, sup_le_iff]; exact ⟨fun k => ⟨k i, k j⟩, fun k l => by obtain rfl | rfl : l = i ∨ l = j := (by omega) <;> tauto⟩
  simp only [e, vecs₂_sup h]
  refine le_antisymm (sup_le ?_ (sup_le ?_ ?_)) fun Φ k => ?_
  · exact fun Φ k m _ n _ => show s ≤ v (Φ m n : F) by simpa [h, h.symm] using mem_deep.1 k (.single i m + .single j n)
  iterate 2
    refine fun Φ k => mem_level.2 fun m a n b => ?_
    have : Φ m n = 0 := by simpa [h, h.symm] using X_pow_dvd_iff.1 (mem_img.1 k) (.single i m + .single j n) (by simpa [h, h.symm])
    simp [this]
  convert Submodule.add_mem_sup (s := fun m n => if m < N ∧ n < N then Φ m n else 0) _
    (Submodule.add_mem_sup (s := fun m n => if m < N then 0 else Φ m n) (t := fun m n => if m < N ∧ ¬n < N then Φ m n else 0) _ _) using 1
  · funext m n; by_cases a : m < N <;> by_cases b : n < N <;> simp [-not_lt, a, b]
  · refine mem_deep.2 fun d => ?_
    rw [coeff_ser₂]; split_ifs with a; exacts [mem_level.1 k _ a.1 _ a.2, by simp]
  all_goals exact mem_img.2 (X_pow_dvd_iff.2 fun d a => by simp [-not_lt, a])

theorem included_vecs₂ {I J : RIdeal (MvPowerSeries (Fin 2) (𝒪 F))} : (vecs₂ i j I : Set (ℕ → ℕ → 𝒪 F)) ⊑ vecs₂ i j J ↔ LevelLE I J := by
  refine included_def.trans (forall₂_congr fun N s => Eq.congr_left ?_)
  rw [Submodule.span_eq, Submodule.span_eq, ← vecs₂_level h, ← vecs₂_sup h, ← sup_assoc]
  refine (Len.comap_apply (ser₂ i j) (X := vecs₂ i j I) (fun _ m => Submodule.mem_sup_left (S := I) m) fun f m => ?_).symm
  obtain ⟨Φ, rfl⟩ := (ser₂_bijective h).2 f
  exact ⟨Φ, m, by simp⟩

end
end QuaternionForms.DiscComparison
