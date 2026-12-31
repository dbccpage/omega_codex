import Gln.GaussianModel.SteinbergForms.FactorTheorem.FactorTheorem.ChainOfForms
import Gln.GaussianModel.SteinbergForms.FactorTheorem.FactorTheorem.RescalingLimit
import Gln.GaussianModel.SteinbergForms.Variety.Flat

namespace SteinbergForms.Variety.Ground.HasForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergForms.Twin SteinbergRankThree.CoordinateGeneration.Modules

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι : Type} [MulAction G P] [Finite ι] {S : Variety Ω G P} {H : Set G}
  {v : S.Var} (h : v.HasForms H) {𝔽 : SubField Ω} {B X : Ω.Sub ι}

include h

theorem mem_of_fixed (c : v.const ≤ 𝔽) (l : 𝔽 ≤ v.field) (k : v.Varies 𝔽 H) (x : v.field X)
    (f : ∀ g, (∀ B : Ω.Sub Unit, 𝔽 B → v.act g B = B) → v.act g X = X) : 𝔽 X := by
  obtain ⟨N, _, t, twin⟩ := exists_twin l (v.flatExt c l)
  refine twin x (eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..))) (by rw [t.a.rk_eq, t.b.rk_eq x])).symm
  suffices k : ∀ ε > 0, exc (t.a X) (t.b X) ≤ (1 + Nat.card ι) * ε from
    le_of_forall_gt_imp_ge_of_dense fun ε p => (k (ε / (1 + Nat.card ι)) (by positivity)).trans_eq (by field_simp)
  intro ε pos
  obtain ⟨κ, _, γ, pγ, k⟩ := k
  obtain ⟨n, w, φ, k⟩ := k (γ / 16) (by positivity)
  obtain ⟨V₀, compact, -, lies⟩ := exists_lies N κ h c w φ pγ pos
  obtain ⟨V, compact, sub⟩ := exists_compact_superset compact
  obtain ⟨Q, covers, good⟩ := exists_near t c compact l x f pos
  obtain ⟨W, nhd, δ, pδ, good⟩ := Cell.eventually_thin.1 (eventually_curry_iff.1 (good 0 Q Q.zero_le le_sup_right))
  obtain ⟨β, ⟨ψ, supp, lies⟩, ne, small⟩ := ((lies V (subset_interior_iff_mem_nhdsSet.1 sub)).and_eventually
    (Cell.thin_ne_zero.and (Cell.thin_support (inter_mem nhd S.nhd_mem)))).exists
  obtain ⟨s, var, le, thin⟩ := (k.and_eventually ((eventually_scale_le (supp.trans covers)).and (eventually_all.2 fun i =>
    (Continuous.tendsto' (f := fun s : Width => s i * β.peak i) (by fun_prop) 0 0 (by simp)).eventually_le_const pδ))).exists
  replace ne := Cell.peak_pos.1 (Cell.peak_scale var.1 β ▸ var.1.mul (Cell.peak_pos.2 ne))
  replace small := Set.subset_inter_iff.1 ((β.supp_scale_subset s).trans small)
  obtain ⟨R, r, o⟩ := exists_on X
  obtain ⟨T, lies, good, m, wide, d⟩ := ((lies s var t).and_eventually ((good _ ne small.1 (Cell.peak_scale var.1 β ▸ thin)).and
    (eventually_wide (S.bound • (s • β).peak) r))).exists
  generalize s • β = α at *
  have space := v.const_space m
  have top : layer t (α, T) 0 = t.b T.space := by
    rw [layer, T.K_zero, ← t.agree (c space), sup_eq_left.2 (t.b.mono (v.field_K m α) (v.const_le space) (T.K_le ..))]
  have size : exc (t.b T.space) (t.b (T.K v.pt α)) = T.unit * α.area := by
    rw [t.b.exc_apply_apply (v.const_le space) (v.field_K m α), S.exc_K ⟨v.subset m, small.2, wide⟩]
  have whole := t.free_b.excess_mul_right_of_indep (Y := t.a X) (Y' := t.b X) (t.mem_b (v.const_le space)) (t.mem_b (v.field_K m α))
    (On.indep (Class.prod _ (t.b.on (v.const_le space) T.on_space) (on_K t m α)) (Class.prod _ (t.a.on o) (t.b.on x o)) d)
  rw [size, inf_comm, sup_comm] at whole
  have rest : exc (layer t (α, T) Q) (t.b (T.K v.pt α)) ≤ ε * (T.unit * α.area) :=
    (excess_mono₃ (layer_anti t _ le) le_rfl).trans (by simpa [layer, exc] using lies)
  rw [← excess_of_ge₂ (layer_anti t _ Q.zero_le), top] at good
  simp only [excessOnPiece] at good
  refine le_of_mul_le_mul_left ?_ (mul_pos T.unit_pos (Cell.area_pos.2 ne))
  grw [← whole, excess_triangle₄ _ (t.b X ⊔ (layer t (α, T) Q).pow ι), good, excess_sup_sup (t.b X), excess_self₃, excess_pow, rest,
    excess_mono₃ (le_refl (t.b T.space)) (show t.b (T.K v.pt α) ≤ layer t (α, T) Q from le_sup_right), size]
  linarith

theorem exists_compact (b : v.field B) {g} (n : v.act g B ≠ B) : ∃ V, IsCompact V ∧ V ⊆ H.centralizer ∧
    ∀ g, (∀ u ∈ H, v.act g (v.act u B) = v.act u B) → ∃ g' ∈ V, ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.field X → v.act g X = v.act g' X := by
  have p := dist_pos.2 n.symm
  obtain ⟨k, L, φ, R, f, r, near⟩ := v.exists_expr_fits b univ_mem (div_pos p (show 0 < (16 : ℝ) by simp))
  let A (u : H) := v.act u B
  refine (exists_lies Ω ι h (v.const.le_adjoin A) (fun i => (L i).width) φ p one_half_pos).imp fun V₀ ⟨compact, z, lies⟩ => ⟨compact, z, fun s fix => ?_⟩
  by_contra bad
  have closed : IsClosed {g | ∀ (ι : Type) (_ : Finite ι) (X : Ω.Sub ι), v.field X → v.act s X = v.act g X} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_biInter fun _ x => isClosed_eq continuous_const (v.act.continuous x)
  obtain ⟨V, compact, sub, out⟩ := exists_compact_between compact closed.isOpen_compl fun g m e => bad ⟨g, m, e _ _ _⟩
  have free : IsFree (⊤ : Class Ω) := fun _ _ _ _ _ _ _ ⟨_, x, y⟩ => Tensor.rk_tens x y
  have agree : v.const.adjoin A ≤ (v.act s).equalizer (.refl v.field) := SubField.adjoin_le.2
    ⟨fun _ _ _ c => by simp [v.const_le c, v.act_const s c], fun u => by simp [A, v.act.mem _ b, fix u u.2]⟩
  let t : Twin Ω (v.const.adjoin A) v.field := ⟨.id Ω, v.act s, ⊤, ⊤, free, free, fun _ => trivial, fun _ => trivial, fun x => by
    have := agree x; simp at this; exact this.2⟩
  have none := layer_zero_le t compact fun g m => by
    obtain ⟨_, _, X, x, n⟩ : ∃ (ι : Type) (_ : Finite ι) (X : Ω.Sub ι), v.field X ∧ v.act s X ≠ v.act g X := by simpa using out m
    exact (fresh t g).le_of_near free trivial trivial (fun l => n (eq_of_le_of_rk_le l (by rw [(v.act g).rk_eq x, (v.act s).rk_eq x])).symm)
      (Twin.near t (v.const.le_adjoin A) x g)
  obtain ⟨β, ⟨ψ, supp, lies⟩, none, ne, small⟩ := ((lies V (subset_interior_iff_mem_nhdsSet.1 sub)).and_eventually
    (none.and (Cell.thin_ne_zero.and (Cell.thin_support S.nhd_mem)))).exists
  obtain ⟨T, lies, none, m, wide, -⟩ := ((lies 1 ⟨Width.pos_one, B, b, fun u m => v.const.adjoin_self A ⟨u, m⟩,
    ⟨L, R, by simp [f], r, by simpa using near.le⟩, g, le_rfl⟩ t).and_eventually ((none ψ supp).and
      (eventually_wide (S.bound • β.peak) Set.countable_empty))).exists
  have size := S.exc_K ⟨v.subset m, small, wide⟩ (s • v.pt)
  simp only [Cell.one_scale, layer, T.K_zero, t, SitedFieldEmbedding.id_apply, v.act_K s m, exc] at lies none size
  linarith [rk_mono none, mul_pos T.unit_pos (Cell.area_pos.2 ne)]

end SteinbergForms.Variety.Ground.HasForms
