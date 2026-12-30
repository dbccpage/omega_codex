import Gln.GaussianModel.AllRanks.LefschetzLift.AmbientSpaces
import Gln.GaussianModel.AllRanks.LefschetzLift.ThickAmbientSpaces

noncomputable section
namespace FormsAsCovers.Near.Lift
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand.Variety
open Grand.Lift (Like home IsSum mixed even_not_odd)
open GaussianFoundations.TestsBoundedBy (even odd)
variable {K L A ι : Type} [OpField K] [OpField L] [Ring A] {S T : Set Site} {n : ℕ} {x y c : K} {μ : ℝ → ℝ}

def Diffuse (y : K) (S : Set Site) (μ : ℝ → ℝ) : Prop := ∀ ⦃n : ℕ⦄, 0 < n → ∃ c, Lies (range even) c ∧ (∀ Λ > 0, μ Λ ≤ ((n : ℝ)⁻¹ + Λ⁻¹) * ‖c‖) ∧
  ∀ g : Fin n → 𝔖, (∀ k t, g k (even t) = even t) → Pairwise (Disjoint on fun k => g k '' S) → ∀ x, (∀ k, g k • (y * c) * x = 0) → c * x = 0

theorem Diffuse.mono (h : Diffuse y S μ) (l : S ⊆ T) : Diffuse y T μ := fun _ p =>
  (h p).imp fun _ h => ⟨h.1, h.2.1, fun g f d => h.2.2 g f fun _ _ n => (d n).mono (image_mono l) (image_mono l)⟩

theorem injective_iff_rk [Fintype ι] (v : ι → K) : (∀ x, (∀ k, v k * c * x = 0) → c * x = 0) ↔ ‖c‖ ≤ Mx.rk (.of fun k (_ : Unit) => v k * c) := by
  let f : K →ₗ[Kᵐᵒᵖ] ι → K := .pi fun k => DistribSMul.toLinearMap Kᵐᵒᵖ K (v k)
  have e := congrArg ENNReal.toReal (Rk.map_add_ker f (QuaternionForms.img c))
  rw [ENNReal.toReal_add (Rk.ne_top _ _) (Rk.ne_top _ _)] at e
  rw [Mx.rk, Mx.img_eq_span, range_unique, show ‖c‖ = _ from (e.trans (Rk_real_img c)).symm, QuaternionForms.img, Submodule.map_span, image_singleton]
  refine Iff.trans (b := QuaternionForms.img c ⊓ f.ker ≤ ⊥) ⟨fun h _ ⟨m, z⟩ => ?_, fun h x z => h ⟨mul_mem_img c x, funext fun k => (mul_assoc ..).symm.trans (z k)⟩⟩
    (Iff.trans ⟨fun h => ?_, fun h => saturated_bot (by simpa [ENNReal.toReal_eq_zero_iff, Rk.ne_top] using! h.antisymm ENNReal.toReal_nonneg)⟩
      (add_le_iff_nonpos_right _).symm)
  · obtain ⟨x, rfl⟩ := QuaternionForms.mem_img.1 m; exact h x fun k => (mul_assoc ..).trans (congrFun z k)
  · exact (congrArg (fun X => (Rk X ⊥).toReal) (bot_unique h)).trans_le (by simp)

def Separates (S : Set Site) (e : ι → Site ↪ Site) : Prop := (∀ k l t, e k (even t) = e l (even t)) ∧ Pairwise (Disjoint on fun k => e k '' S)

theorem Separates.rk_eq [Fintype ι] {e f : ι → Site ↪ Site} (a : Separates S e) (b : Separates S f) (o : Lies (S ∪ range even) x) :
    Mx.rk (.of fun k (_ : Unit) => move (e k) x) = Mx.rk (.of fun k (_ : Unit) => move (f k) x) := by
  obtain ⟨T, sub, c, o⟩ := o.exists_countable
  have := c.to_subtype
  have key {e f : ι → Site ↪ Site} (a : Separates S e) (b : Separates S f) : FactorsThrough (fun p : ι × T => f p.1 p.2) fun p => e p.1 p.2 := by
    rintro ⟨k, s, p⟩ ⟨l, t, q⟩ (h : e k s = e l t)
    change f k s = f l t
    obtain p | ⟨s, rfl⟩ := sub p; swap; rw [b.1 k l, (e l).injective ((a.1 ..).trans h)]
    obtain q | ⟨t, rfl⟩ := sub q; swap; rw [b.1 l k, (e k).injective (h.trans (a.1 ..))]
    obtain rfl : k = l := not_not.1 fun n => disjoint_left.1 (a.2 n) ⟨s, p, h⟩ ⟨t, q, rfl⟩
    rw [(e k).injective h]
  obtain ⟨g, h⟩ := GaussianFoundations.Site.exists_extend (f := extend (fun p : ι × T => e p.1 p.2) (fun p => f p.1 p.2) id) (countable_range fun p : ι × T => e p.1 p.2) <| by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    exact key b a (((key a b).extend_apply _ p).symm.trans (h.trans ((key a b).extend_apply _ q)))
  refine (Mx.rk_map (φ := MulSemiringAction.toRingHom 𝔖 K g) (by simp) _).symm.trans (congrArg _ (Matrix.ext fun k _ => Grand.Lift.smul_move o fun t m => ?_))
  exact (h _ ⟨(k, ⟨t, m⟩), rfl⟩).trans ((key a b).extend_apply _ (k, ⟨t, m⟩))

theorem exists_separate (c : S.Countable) (l : S ⊆ range odd) (n) : ∃ g : Fin n → 𝔖, (∀ k t, g k (even t) = even t) ∧ Pairwise (Disjoint on fun k => g k '' S) :=
  let ⟨_, g, _, _, sub, fix, apart⟩ := Grand.Lift.exists_copies c l
  ⟨(g ·.1), fun _ t => fix _ _ fun m => even_not_odd t (sub m), apart.comp_of_injective Fin.val_injective⟩

theorem diffuse_iff (few : S.Countable) (l : S ⊆ range odd) (o : Lies (S ∪ range even) y) (p : Lies (range even) c) {e : Fin n → Site ↪ Site} (s : Separates S e) :
    (∀ g : Fin n → 𝔖, (∀ k t, g k (even t) = even t) → Pairwise (Disjoint on fun k => g k '' S) → ∀ x, (∀ k, g k • (y * c) * x = 0) → c * x = 0) ↔
      ‖c‖ ≤ Mx.rk (.of fun k (_ : Unit) => move (e k) (y * c)) := by
  have key (g : Fin n → 𝔖) (f : ∀ k t, g k (even t) = even t) d : (∀ x, (∀ k, g k • (y * c) * x = 0) → c * x = 0) ↔ ‖c‖ ≤ Mx.rk _ := Iff.trans (by
      have k i : g i • c = c := p.fixed (forall_mem_range.2 (f i))
      have m i (x : K) : move (g i).toEmbedding x = g i • x := move_eq _ (Nominal.lies x) fun _ _ => rfl
      simpa only [m, smul_mul', k] using injective_iff_rk (c := c) (g · • y))
    (iff_of_eq (congrArg (‖c‖ ≤ ·) (Separates.rk_eq (e := fun k => (g k).toEmbedding) ⟨by simp [f], d⟩ s (lies_mul o (p.mono subset_union_right)))))
  obtain ⟨g, f, d⟩ := exists_separate few l n
  exact ⟨fun h => (key g f d).1 (h g f d), fun h g f d => (key g f d).2 h⟩

theorem Diffuse.sum {ρ σ : A →+* K} {a} (h : Diffuse (ρ a) S μ) (sum : IsSum S (fun _ : ι => ρ) σ) (l : S ⊆ range odd) (o : Lies (S ∪ range even) (ρ a))
    (o' : Lies (S ∪ range even) (σ a)) : Diffuse (σ a) S μ := fun n pos => (h pos).imp fun c ⟨p, big, inj⟩ => ⟨p, big, fun g f d => by
  obtain ⟨s, u, v, site, one, -, -, comm⟩ := sum
  have off : Disjoint S (range even) := disjoint_halves.symm.mono_left l
  suffices ∀ (t : Finset (Fin n)) x, (∀ k, g k • ((if k ∈ t then σ a else ρ a) * c) * x = 0) → c * x = 0 by simpa using this .univ
  intro t
  induction t using Finset.induction with
  | empty => simpa using inj g f d
  | insert i t new ih =>
    intro x z
    have uc q : Commute (g i • u q) c := (p.fixed (forall_mem_range.2 (f i))) ▸ ((site q).1.apart p off).commute.map (MulSemiringAction.toRingHom 𝔖 K (g i))
    have this q : g i • u q * (c * x) = 0 := ((uc q).left_comm x).trans <| ih _ fun k => .trans (by
      rw [← mul_assoc, ← mul_assoc]; congr 1
      obtain rfl | ne := eq_or_ne k i
      · rw [← smul_mul', ← smul_mul', ite_eq_right new, ite_eq_left (by simp), ← mul_assoc, (comm q a).2, ((site q).1.apart p off).commute.right_comm]
      simp only [Finset.mem_insert, ne, false_or]
      refine (((lies_mul (by split <;> assumption) (p.mono (subset_union_right (s := S)))).image (g k)).apart ((site q).1.image (g i)) ?_).commute
      rw [image_union, image_congr (s := range even) (g := g i) (by simp [f])]
      exact (d ne).sup_left ((disjoint_image_iff (g i).injective).2 off.symm)) (mul_eq_zero_of_right (g i • u q) (z k))
    simpa [Finset.smul_sum, Finset.sum_mul, mul_assoc, this] using congr(g i • $one * (c * x)).symm⟩

theorem Diffuse.like {R : Subring K} {j : K →ₒ L} {φ} {y : R} (h : Diffuse y.1 S μ) (like : Like j R.subtype φ) (few : S.Countable) (l : S ⊆ range odd)
    (o : Lies (S ∪ range even) y.1) (const : ∀ c, Lies (range even) c → c ∈ R) : Diffuse (φ y) {home} μ := fun n pos => by
  classical
  obtain ⟨c, p, big, inj⟩ := h pos
  have e : φ ⟨c, const c p⟩ = j c := like.const _ (p.mono disjoint_halves.subset_compl_right)
  obtain ⟨u⟩ : Nonempty (Fin n ↪ Site) := ⟨Fin.valEmbedding.trans (Infinite.natEmbedding _)⟩
  obtain ⟨g, fix, moves, rk⟩ : ∃ g : Fin n → 𝔖, (∀ k t, g k (even t) = even t) ∧ (∀ k, g k home = odd (u k)) ∧
      ∀ z, Mx.rk (.of fun k (_ : Unit) => g k • φ z) = Mx.rk (.of fun k (_ : Unit) => move (mixed (range odd) (odd (u k))) z.1) :=
    ⟨_, fun _ t => Equiv.swap_apply_of_ne_of_ne (fun e => even_not_odd t ⟨_, e.symm⟩) fun e => even_not_odd t ⟨_, e.symm⟩, fun _ => Equiv.swap_apply_left ..,
      fun z => like.rk u fun _ : Unit => z⟩
  have a : Separates {home} fun k => (g k).toEmbedding := ⟨by simp [fix], fun a b n => by
    simp only [onFun, image_singleton, Equiv.coe_toEmbedding, moves]; simpa using n⟩
  have b : Separates S fun k => mixed (range odd) (odd (u k)) := by
    refine ⟨fun _ _ t => by simp only [Grand.Lift.mixed_of_not (even_not_odd t)], fun a b n => disjoint_left.2 ?_⟩
    rintro _ ⟨s, p, rfl⟩ ⟨t, q, e⟩
    simp [Grand.Lift.mixed_of_mem (l p), Grand.Lift.mixed_of_mem (l q), Grand.Lift.slot_apply, n.symm] at e
  have o' : Lies ({home} ∪ range even) (φ y) := singleton_union ▸ like.lies y (o.mono (union_subset_union_left _ l))
  refine ⟨j c, j.lies_iff.2 p, by simpa using big, (diffuse_iff (countable_singleton _) (singleton_subset_iff.2 (mem_range_self _)) o' (j.lies_iff.2 p) a).2 ?_⟩
  have m i (x : L) : move (g i).toEmbedding x = g i • x := move_eq _ (Nominal.lies x) fun _ _ => rfl
  rw [OpHom.rank_map]
  simp only [m, ← e, ← map_mul, rk]; exact (diffuse_iff few l o p b).1 inj

open scoped Grand.Lift in
theorem lies_ultra {K : ℕ → Type} [∀ n, OpField (K n)] (φ : Grand.Lift.Ultra L K) {x : ∀ n, K n} (h : ∀ n, Lies S (x n)) : Lies S (φ.toNHom x) := by
  choose T l c o using h
  exact φ.toNHom.lies ⟨⋃ n, T n, iUnion_subset l, countable_iUnion c, fun g f => funext fun n => o n g fun _ m => f _ (mem_iUnion_of_mem n m)⟩

open scoped Grand.Lift in
theorem Diffuse.ultra {F : ℕ → Type} [∀ n, OpField (F n)] (φ : Grand.Lift.Ultra L F) (j : ∀ n, K →ₒ F n) {y : ∀ n, F n} {e : ℕ → ℝ → ℝ}
    (h : ∀ n, Diffuse (y n) S (e n)) (le : ∀ Λ > 0, ∀ᶠ n in hyperfilter ℕ, μ Λ ≤ e n Λ) : Diffuse (φ.toNHom y) S μ := fun n pos => by
  choose c p big inj using fun i => h i pos
  refine ⟨_, lies_ultra φ p, fun Λ z => ge_of_tendsto ((φ.tendsto c).const_mul _) ((le Λ z).mono fun i l => l.trans (big i Λ z)), fun g f d => ?_⟩
  have fix {K : Type} [OpField K] {c : K} (p : Lies (range even) c) k : g k • c = c := p.fixed (forall_mem_range.2 (f k))
  replace inj i := inj i g f d
  simp only [smul_mul', fix (p _), fix (lies_ultra φ p), injective_iff_rk] at inj ⊢
  simpa using le_of_tendsto_of_tendsto' (φ.tendsto c) (φ.tendsto_rk j fun k (_ : Unit) => g k • y * c) inj

end FormsAsCovers.Near.Lift
