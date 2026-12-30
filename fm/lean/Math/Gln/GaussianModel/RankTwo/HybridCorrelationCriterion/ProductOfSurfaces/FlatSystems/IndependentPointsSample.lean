import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.Flat
import Gln.GaussianModel.RankTwo.BaseChange.Values.FlatAtIndependentPointsSample

noncomputable section
namespace RankTwoForms.Hybrid.MultiSurfaceFunctions
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset RankTwoForms.Values
open scoped BigOperators

variable {k k' : Lin} [Tensor k] [Tensor k'] {I ι α : Type} {𝒰 : Ultrafilter I} [Finite ι] [Fintype α] {R : Set Site} {ε δ ρ : ℝ} {m : ℕ} {C : k.Sub ι}

def tuples (𝒰 : Ultrafilter I) : ∀ m : ℕ, Ultrafilter (Fin m → I)
  | 0 => pure Fin.elim0
  | m + 1 => (tuples 𝒰 m).bind fun z => 𝒰.map (Fin.snoc (α := fun _ => I) z)

def Samples (ε : ℝ) (Y : (FieldUltrapower 𝒰 k).Sub ι) (v : α → k.Sub ι) : Prop :=
  ∀ {K : Lin} [Tensor K] (σ : SitedFieldEmbedding k K) (C : K.Sub ι), |(𝔼 a, rk (C ⊓ σ (v a))) - rk (udiag 𝒰 K C ⊓ σ.upow 𝒰 Y)| ≤ ε

theorem Samples.mono {Y : (FieldUltrapower 𝒰 k).Sub ι} {v : α → k.Sub ι} (h : Samples δ Y v) (l : δ ≤ ε) : Samples ε Y v := fun σ C => (h σ C).trans l

theorem Samples.self {Y : (FieldUltrapower 𝒰 k).Sub ι} {v : α → k.Sub ι} (h : Samples ε Y v) (C) : |(𝔼 j, rk (C ⊓ v j)) - rk (udiag 𝒰 k C ⊓ Y)| ≤ ε := by
  simpa using h (.id k) C

theorem eventually_tuples {p : (Fin (m + 1) → I) → Prop} :
    (∀ᶠ z in tuples 𝒰 (m + 1), p z) ↔ ∀ᶠ z : Fin m → I in tuples 𝒰 m, ∀ᶠ n : I in 𝒰, p (Fin.snoc z n) := Iff.rfl

theorem tendsto_tuples (a : Fin m) : Tendsto (fun z : Fin m → I => z a) (tuples 𝒰 m) 𝒰 := by
  induction m with
  | zero => exact a.elim0
  | succ m h =>
    refine fun s hs => eventually_tuples.2 ?_
    induction a using Fin.lastCases with
    | last => exact .of_forall fun _ => by simpa
    | cast a => exact ((h a).eventually hs).mono fun z h => .of_forall fun _ => by simpa

theorem eventually_forall {p : I → Prop} (h : ∀ᶠ n in 𝒰, p n) : ∀ᶠ z : Fin m → I in tuples 𝒰 m, ∀ a, p (z a) :=
  Filter.eventually_all.2 fun a => (tendsto_tuples a).eventually h

theorem tendsto_pow {f : (Fin m → I) → ℝ} (b : Bdd f) : Tendsto f (tuples 𝒰 m) (𝓝 ((ultrafilterLimitMean 𝒰).pow m f)) := by
  induction m with
  | zero => exact tendsto_pure_nhds ..
  | succ m h =>
    refine tendsto_nhds.2 fun s o x => eventually_tuples.2 ?_
    rw [Weight.pow_succ_apply'] at x
    have t (z) := tendsto_ultrafilterLimitMean 𝒰 _ (b.comp (Fin.snoc z))
    obtain ⟨C, b⟩ := b
    exact ((h ⟨C, fun z => le_of_tendsto' (t z).abs fun _ => b _⟩).eventually (o.mem_nhds x)).mono fun z x => t z (o.mem_nhds x)

variable [Countable I]

theorem exists_terms [Complete k] [IsRich k] {A : (FieldUltrapower 𝒰 k).Sub ι} (c : R.Countable) (o : On Rᶜ A) :
    ∃ a : I → k.Sub ι, ulim 𝒰 a = A ∧ ∀ n, On Rᶜ (a n) ∧ rk A ≤ rk (a n) := by
  obtain ⟨a, _, oa, rfl⟩ := exists_ultralimit_on o
  have (n : I) : ∃ X, On Rᶜ X ∧ a n ≤ X ∧ rk X = max (rk (a n)) (rk (ulim 𝒰 a)) := by
    obtain ⟨X, -, l, -, r⟩ := rich_top.exists_between (N' := a n) (N := ⊤) trivial trivial le_top (le_max_left _ (rk (ulim 𝒰 a))) (by simp [rk_le_card])
    obtain ⟨g, e, o⟩ := Maass.exists_perm_off c (oa n) X
    exact ⟨_, o, e ▸ (perm g).mono l, by simpa⟩
  choose b o l r using this
  refine ⟨b, (eq_of_le_of_rk_le (ultralimit_mono₄ (.of_forall l)) (rk_ultralimit_eq ?_).le).symm, fun n => ⟨o n, by simp [r]⟩⟩
  simpa [r] using (tendsto_rk_ultralimit 𝒰 a).max (tendsto_const_nhds (x := rk (ulim 𝒰 a)))

theorem Presents.eventually {a : I → k'.Sub Unit} {y : I → k.Sub ι} {f : SitedFieldEmbedding k' k} (h : Presents δ (f.upow 𝒰 (ulim 𝒰 a)) C (ulim 𝒰 y))
    (p : rk (ulim 𝒰 a) < 1) (l : δ < ε) : ∀ᶠ n in 𝒰, PresentsAt (1 - rk (ulim 𝒰 a)) ε (f (a n)) C (y n) := by
  have x := h.1
  rw [Emb.rk_eq] at x
  filter_upwards [(tendsto_exc_ultralimit 𝒰 (fun _ => C) fun n => (f (a n)).pow ι ⊔ y n).eventually_le_const
    (lt_of_le_of_lt (by simpa using x) (mul_lt_mul_of_pos_left l (sub_pos.2 p))),
    (tendsto_rk_ultralimit 𝒰 y).eventually_le_const (h.2.trans_lt (add_lt_add_right l _))] with n p q using ⟨p, q⟩

theorem Flat.eventually [Complete k] {a : I → k.Sub Unit} (h : Flat ε (ulim 𝒰 a)) (r : ∀ n, rk (ulim 𝒰 a) ≤ rk (a n))
    (d : 0 < δ) (l : 9 < δ ^ 2 * (1 - rk (ulim 𝒰 a)) * m) :
    ∀ᶠ z : Fin m → I in tuples 𝒰 m, FlatAt (1 - rk (ulim 𝒰 a)) (ε + δ) fun j => a (z j) := by
  have p := sub_pos.2 h.pos
  have f := (flat_iff h.pos).1 h
  rw [← Lax.map_top (udiag 𝒰 k).toLax, rawHull_eq] at f
  generalize rk (ulim 𝒰 a) = x at *
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by norm_num [e] at l
  have s := (ultrafilterLimitMean 𝒰).hull_le_mean_sample (Λ := (1 - x)⁻¹) ⊤ a m0
  have : √((1 - x)⁻¹ / m) < δ / 3 := by rw [Real.sqrt_lt' (by positivity)]; field_simp; linarith
  simp only [rk_top, Nat.card_unique, Nat.cast_one] at s
  exact ((tendsto_pow (f := fun z : Fin m → I => (Weight.uniform _).hull (1 - x)⁻¹ ⊤ fun j => a (z j)) (by fun_prop)).eventually_const_le
    (show 1 - (ε + δ) < _ by linarith)).mono fun z h => ⟨p, fun j => by linarith [r (z j)], h⟩

theorem samples [Complete k] [Nonempty α] {a : α → k.Sub Unit} {v : α → k.Sub ι} {A} {Y : (FieldUltrapower 𝒰 k).Sub ι} (h : FlatAt ρ ε a)
    (p : ∀ j, PresentsAt ρ ε (a j) C (v j)) (H : Flat ε A) (P : Presents ε A C Y) (c : R.Countable)
    (oa : ∀ j, On Rᶜ (a j)) (ov : ∀ j, On R (v j)) (oA : On Rᶜ A) (oY : On R Y) : Samples (2 * (Nat.card ι + 2) * ε) Y v := by
  suffices ∀ {K : Lin} [Tensor K] [Complete K] (σ : SitedFieldEmbedding k K) (X : K.Sub ι), |(𝔼 j, rk (X ⊓ σ (v j))) - rk (udiag 𝒰 K X ⊓ σ.upow 𝒰 Y)| ≤ 2 * (Nat.card ι + 2) * ε by
    intro K _ σ X
    have := this ((Fun.const K).comp σ) (Fun.const K X)
    rw [← ultrapower_diagonal (Fun.const K), SitedFieldEmbedding.upow, SitedFieldEmbedding.upow, SitedFieldEmbedding.uprod_comp] at this
    simpa only [SitedFieldEmbedding.comp_apply, ← Hom.map_inf, Emb.rk_eq] using this
  intro K _ _ σ X
  obtain ⟨U, u, oA', oa'⟩ := Site.exists_large ((eventually_on A).and (Filter.eventually_all.2 fun j => eventually_on (a j)))
  obtain ⟨g, T, f, -, d, d', o⟩ := exists_perm_fresh c u X
  have x := (h.emb σ).abs_rk_inf (X := perm g X) (fun j => (p j).emb σ) (fun j => On.indep_compl o (σ.on (by sites [oa j, oa' j])))
    fun j => On.indep_compl (σ.on (ov j)) (σ.on (oa j))
  have y := (P.emb σ).abs_rk_inf (H.map σ) (SitedFieldEmbedding.on _ (by sites)) (On.inl (SitedFieldEmbedding.on _ oY)) o
  have e {L : Lin} [Tensor L] (X : L.Sub ι) {Z} (o : On R Z) : rk (perm g X ⊓ Z) = rk (X ⊓ Z) := by
    rw [← (perm g).rk_eq (X ⊓ Z), Hom.map_inf, On.fixed o f]
  simp only [SitedFieldEmbedding.map_perm, e _ (σ.on (ov _)), e _ ((σ.upow 𝒰).on oY), abs_le] at x y ⊢
  constructor <;> linarith

end RankTwoForms.Hybrid.MultiSurfaceFunctions
