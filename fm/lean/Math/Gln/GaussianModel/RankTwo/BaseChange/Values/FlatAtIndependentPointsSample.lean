import Gln.GaussianModel.RankTwo.BaseChange.Values.FlatSystems
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.RandomPoints
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset
open scoped BigOperators

variable {k k' : Lin} [Tensor k] [Tensor k'] {ι κ α : Type} [Finite ι] [Finite κ] [Fintype α] {R : Set Site} {ε δ ρ : ℝ} {m : ℕ}

namespace Fun

theorem eventually_tuples {p : (Fin (m + 1) → ℕ) → Prop} :
    (∀ᶠ z in tuples (m + 1), p z) ↔ ∀ᶠ z : Fin m → ℕ in tuples m, ∀ᶠ n : ℕ in hyperfilter ℕ, p (Fin.snoc z n) := Iff.rfl

theorem tendsto_tuples (a : Fin m) : Tendsto (fun z : Fin m → ℕ => z a) (tuples m) (hyperfilter ℕ) := by
  induction m with
  | zero => exact a.elim0
  | succ m h =>
    refine fun s hs => eventually_tuples.2 ?_
    induction a using Fin.lastCases with
    | last => exact .of_forall fun _ => by simpa
    | cast a => exact ((h a).eventually hs).mono fun z h => .of_forall fun _ => by simpa

theorem eventually_forall {p : ℕ → Prop} (h : ∀ᶠ n in hyperfilter ℕ, p n) : ∀ᶠ z : Fin m → ℕ in tuples m, ∀ a, p (z a) :=
  Filter.eventually_all.2 fun a => (tendsto_tuples a).eventually h

theorem tendsto_pow {f : (Fin m → ℕ) → ℝ} (b : Bdd f) : Tendsto f (tuples m) (𝓝 (mean.pow m f)) := by
  induction m with
  | zero => exact tendsto_pure_nhds ..
  | succ m h =>
    refine tendsto_nhds.2 fun s o x => eventually_tuples.2 ?_
    rw [Weight.pow_succ_apply'] at x
    have t (z) := tendsto_ultrafilterLimitMean (hyperfilter ℕ) _ (b.comp (Fin.snoc z))
    obtain ⟨C, b⟩ := b
    exact ((h ⟨C, fun z => le_of_tendsto' (t z).abs fun _ => b _⟩).eventually (o.mem_nhds x)).mono fun z x => t z (o.mem_nhds x)

theorem exists_terms [Complete k] [IsRich k] {A : (Fun k).Sub ι} (c : R.Countable) (o : On Rᶜ A) :
    ∃ a : ℕ → k.Sub ι, ulim _ a = A ∧ ∀ n, On Rᶜ (a n) ∧ rk A ≤ rk (a n) := by
  obtain ⟨a, _, oa, rfl⟩ := exists_ultralimit_on o
  have (n : ℕ) : ∃ X, On Rᶜ X ∧ a n ≤ X ∧ rk X = max (rk (a n)) (rk (ulim (hyperfilter ℕ) a)) := by
    obtain ⟨X, -, l, -, r⟩ := rich_top.exists_between (N' := a n) (N := ⊤) trivial trivial le_top (le_max_left _ (rk (ulim (hyperfilter ℕ) a))) (by simp [rk_le_card])
    obtain ⟨g, e, o⟩ := Maass.exists_perm_off c (oa n) X
    exact ⟨_, o, e ▸ (perm g).mono l, by simpa⟩
  choose b o l r using this
  refine ⟨b, (eq_of_le_of_rk_le (ultralimit_mono₄ (.of_forall l)) (rk_ultralimit_eq ?_).le).symm, fun n => ⟨o n, by simp [r]⟩⟩
  simpa [r] using (tendsto_rk_ultralimit (hyperfilter ℕ) a).max (tendsto_const_nhds (x := rk (ulim (hyperfilter ℕ) a)))

end Fun

namespace Values

structure FlatAt (ρ ε : ℝ) (a : α → k.Sub Unit) : Prop where
  pos : 0 < ρ
  rank (j) : 1 - rk (a j) ≤ ρ
  hull : 1 - ε ≤ (Weight.uniform α).hull ρ⁻¹ ⊤ a

structure PresentsAt (ρ ε : ℝ) (a : k.Sub Unit) (C y : k.Sub ι) : Prop where
  exc_le : exc C (a.pow ι ⊔ y) ≤ ρ * ε
  rk_le : rk y ≤ rk C + ε

theorem off_perm {X : k.Sub ι} {g : Equiv.Perm Site} (o : On Rᶜ X) (f : ∀ s ∈ R, g s = s) : On Rᶜ (perm g X) :=
  on_perm.2 (On.mono o fun _ n m => n (g.injective (f _ m) ▸ m))

variable {a : α → k.Sub Unit} {v : α → k.Sub ι} {C X : k.Sub ι}

theorem PresentsAt.emb {a y} (h : PresentsAt ρ ε a C y) (σ : SitedFieldEmbedding k k') : PresentsAt ρ ε (σ a) (σ C) (σ y) :=
  ⟨by rw [← Lax.map_pow, ← Hom.map_sup, Emb.excess_hom_eq]; exact h.1, by simpa using h.2⟩

theorem _root_.RankTwoForms.Fun.Presents.eventually {a : ℕ → k'.Sub Unit} {y : ℕ → k.Sub ι} {f : SitedFieldEmbedding k' k} (h : Fun.Presents δ (Fun.map f (ulim _ a)) C (ulim _ y))
    (p : rk (ulim (hyperfilter ℕ) a) < 1) (l : δ < ε) : ∀ᶠ n in hyperfilter ℕ, PresentsAt (1 - rk (ulim (hyperfilter ℕ) a)) ε (f (a n)) C (y n) := by
  have x := h.1
  rw [Emb.rk_eq] at x
  filter_upwards [(tendsto_exc_ultralimit _ (fun _ => C) fun n => (f (a n)).pow ι ⊔ y n).eventually_le_const
    (lt_of_le_of_lt (by simpa using x) (mul_lt_mul_of_pos_left l (sub_pos.2 p))),
    (tendsto_rk_ultralimit _ y).eventually_le_const (h.2.trans_lt (add_lt_add_right l _))] with n p q using ⟨p, q⟩

theorem _root_.RankTwoForms.Fun.Flat.eventually [Complete k] {a : ℕ → k.Sub Unit} (h : Fun.Flat ε (ulim _ a)) (r : ∀ n, rk (ulim (hyperfilter ℕ) a) ≤ rk (a n))
    (d : 0 < δ) (l : 9 < δ ^ 2 * (1 - rk (ulim (hyperfilter ℕ) a)) * m) :
    ∀ᶠ z : Fin m → ℕ in Fun.tuples m, FlatAt (1 - rk (ulim (hyperfilter ℕ) a)) (ε + δ) fun j => a (z j) := by
  have p := sub_pos.2 h.pos
  have f := (Fun.flat_iff h.pos).1 h
  rw [← Lax.map_top (Fun.const k).toLax, Fun.rawHull_eq] at f
  generalize rk (ulim (hyperfilter ℕ) a) = x at *
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by norm_num [e] at l
  have s := Fun.mean.hull_le_mean_sample (Λ := (1 - x)⁻¹) ⊤ a m0
  have : √((1 - x)⁻¹ / m) < δ / 3 := by rw [Real.sqrt_lt' (by positivity)]; field_simp; linarith
  simp only [rk_top, Nat.card_unique, Nat.cast_one] at s
  exact ((Fun.tendsto_pow (f := fun z : Fin m → ℕ => (Weight.uniform _).hull (1 - x)⁻¹ ⊤ fun j => a (z j)) (by fun_prop)).eventually_const_le
    (show 1 - (ε + δ) < _ by linarith)).mono fun z h => ⟨p, fun j => by linarith [r (z j)], h⟩

namespace FlatAt
variable (h : FlatAt ρ ε a)
include h

theorem mono (l : ε ≤ δ) : FlatAt ρ δ a := ⟨h.1, h.2, by linarith [h.3]⟩

theorem nonneg : 0 ≤ ε := by simpa using h.3.trans (Weight.hull_le_rk ..)

theorem emb [Complete k] [Complete k'] (σ : SitedFieldEmbedding k k') : FlatAt ρ ε fun j => σ (a j) :=
  ⟨h.1, by simpa using h.2, by simpa [← Weight.hull_emb _ σ ⊤ a (inv_nonneg.2 h.1.le)] using h.3⟩

variable [Nonempty α]

theorem le_pow (K : k.Sub ι) : ρ * (rk K - Nat.card ι * ε) ≤ 𝔼 j, exc K ((a j).pow ι) := by
  have p : (0 : ℝ) < Fintype.card α := by positivity
  have := Falls.copies (P := ⊤) (N := ⊤) (A := a) (c := Fintype.card α * ρ) (s := Fintype.card α * ρ * ε) (fun K _ _ => by
    have := h.3.trans (Weight.hull_le _ _ _ _ K)
    simp only [excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, Weight.share, Weight.uniform_apply] at this
    have := (le_div_iff₀ p).1 ((le_inv_mul_iff₀ h.1).1 (sub_le_iff_le_add'.2 this))
    linarith) ι K trivial (by simp)
  rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ p]; linarith

theorem rk_le (i : ∀ j, Indep (v j) (a j)) (e : ∀ j, exc C ((a j).pow ι ⊔ v j) ≤ ρ * δ) : rk C ≤ (𝔼 j, rk (v j)) + δ + Nat.card ι * ε := by
  have := (h.le_pow C).trans (expect_le_expect (g := fun j => ρ * δ + ρ * rk (v j)) fun j _ =>
    (excess_pow_le_excess_pow_sup (i j) C).trans (add_le_add (e j) (mul_le_mul_of_nonneg_right (h.2 j) (rk_nonneg _))))
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at this
  exact le_of_mul_le_mul_left (by linarith) h.1

theorem abs_rk_inf (p : ∀ j, PresentsAt ρ ε (a j) C (v j)) (i : ∀ j, Indep X (a j)) (i' : ∀ j, Indep (v j) (a j)) :
    |rk (X ⊓ C) - 𝔼 j, rk (X ⊓ v j)| ≤ (Nat.card ι + 2) * ε := by
  have z (j) := excess_eq_zero₂.2 (le_sup_right (a := (a j).pow ι) (b := X))
  have lo := h.rk_le (C := X ⊓ C) (δ := ε) (fun j => (i j).inf_left (i' j)) fun j => by linarith [excess_inf_le_add_of_indep (i j) (i' j) X C, z j, (p j).1]
  have hi := h.rk_le (C := X ⊔ C) (δ := ε) (fun j => (i j).sup_left (i' j)) fun j => by linarith [rankModulo_sup_le_add ((a j).pow ι) X (v j) X C, z j, (p j).1]
  have := expect_le univ_nonempty (f := fun j => rk (X ⊔ v j) + rk (X ⊓ v j)) (a := rk X + rk C + ε) fun j _ => by linarith [rk_sup_add_inf X (v j), (p j).2]
  rw [expect_add_distrib] at this
  exact abs_le.2 ⟨by linarith [rk_sup_add_inf X C], by linarith [h.nonneg]⟩

theorem samples [Complete k] {A Y} (p : ∀ j, PresentsAt ρ ε (a j) C (v j)) (H : Fun.Flat ε A) (P : Fun.Presents ε A C Y) (c : R.Countable)
    (oa : ∀ j, On Rᶜ (a j)) (ov : ∀ j, On R (v j)) (oA : On Rᶜ A) (oY : On R Y) : Fun.Samples (2 * (Nat.card ι + 2) * ε) Y v := by
  suffices ∀ {K : Lin} [Tensor K] [Complete K] (σ : SitedFieldEmbedding k K) (X : K.Sub ι), |(𝔼 j, rk (X ⊓ σ (v j))) - rk (Fun.const K X ⊓ Fun.map σ Y)| ≤ 2 * (Nat.card ι + 2) * ε by
    intro K _ σ X
    have := this ((Fun.const K).comp σ) (Fun.const K X)
    rw [← Fun.map_const (Fun.const K), Fun.map, Fun.map, SitedFieldEmbedding.upow, SitedFieldEmbedding.upow, SitedFieldEmbedding.uprod_comp] at this
    simpa only [SitedFieldEmbedding.comp_apply, ← Hom.map_inf, Emb.rk_eq] using this
  intro K _ _ σ X
  obtain ⟨U, u, oA', oa'⟩ := Site.exists_large ((eventually_on A).and (Filter.eventually_all.2 fun j => eventually_on (a j)))
  obtain ⟨g, T, f, -, d, d', o⟩ := exists_perm_fresh c u X
  have x := (h.emb σ).abs_rk_inf (X := perm g X) (fun j => (p j).emb σ) (fun j => On.indep_compl o (σ.on (by sites [oa j, oa' j])))
    fun j => On.indep_compl (σ.on (ov j)) (σ.on (oa j))
  have y := (P.emb σ).abs_rk_inf (H.map σ) (SitedFieldEmbedding.on _ (by sites)) (On.inl (SitedFieldEmbedding.on _ oY)) o
  have e {L : Lin} [Tensor L] (X : L.Sub ι) {Z} (o : On R Z) : rk (perm g X ⊓ Z) = rk (X ⊓ Z) := by
    rw [← (perm g).rk_eq (X ⊓ Z), Hom.map_inf, On.fixed o f]
  simp only [SitedFieldEmbedding.map_perm, e _ (σ.on (ov _)), e _ ((Fun.map σ).on oY), abs_le] at x y ⊢
  constructor <;> linarith

end FlatAt
end Values

theorem Fun.Samples.mono {Y} {v : α → k.Sub ι} (h : Fun.Samples δ Y v) (l : δ ≤ ε) : Fun.Samples ε Y v := fun σ C => (h σ C).trans l

theorem Fun.Samples.self {Y} {v : α → k.Sub ι} (h : Fun.Samples ε Y v) (C) : |(𝔼 j, rk (C ⊓ v j)) - rk (Fun.const k C ⊓ Y)| ≤ ε := by
  simpa using h (.id k) C

end RankTwoForms
