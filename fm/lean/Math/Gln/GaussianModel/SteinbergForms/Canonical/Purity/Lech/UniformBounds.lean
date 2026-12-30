import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.RationalPointApproximationSample
import Gln.GaussianModel.SteinbergForms.Sheets.Tightness.Main

noncomputable section
namespace SteinbergForms.Canonical.Folding
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Canonical.Types
open scoped BigOperators
variable {E F K : Lin} [Tensor E] [Tensor F] [Tensor K] [ValuedField K] {I Λ Q P α ι κ : Type} [Finite α] [Finite ι] [Finite κ] [TopologicalSpace Q] {c : SitedFieldEmbedding E F}
  {coord : Λ → F.Sub Unit} {θ θ' ε : ℝ}

theorem excMod_of_test {x y : SitedFieldEmbedding E K} (p : 0 < θ) (q : 0 < θ') (h : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) X, test θ f (x X) = test θ' f (y X))
    (A B : E.Sub ι) : excMod θ (x A) (x B) = excMod θ' (y A) (y B) := by
  rw [excMod_eq_test _ _ p, excMod_eq_test _ _ q, ← Lax.map_prod, ← Lax.map_prod, h, Emb.rk_eq, Emb.rk_eq]

theorem eventually_of_local [CompactSpace Q] {l : Filter I} (pos : I → Q) {p : I → Prop} (h : ∀ q, ∃ V ∈ 𝓝 q, ∀ᶠ y in l, pos y ∈ V → p y) : ∀ᶠ y in l, p y := by
  choose V m h using h
  obtain ⟨s, -, k⟩ := isCompact_univ.elim_nhds_subcover V fun q _ => m q
  filter_upwards [s.eventually_all.2 fun q _ => h q] with y h
  obtain ⟨q, a, b⟩ := Set.mem_iUnion₂.1 (k (Set.mem_univ (pos y)))
  exact h q a b

def Keeps (l : Filter I) (y : I → Galois.Point F K) (m : I → ℝ) (A B : F.Sub ι) : Prop :=
  ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in l, exc A B - ε ≤ excMod (θ * m i) (y i A) (y i B)

variable [Complete E] [Complete F]

theorem exists_test {l : Filter I} {y : I → Galois.Point F K} {m : I → ℝ} (pos : ∀ i, 0 < m i) (gen : c.range.adjoin coord = ⊤) (move : ∀ g a, ∃ b, coord b = perm g (coord a))
    (const : ∀ {ι : Type} [Finite ι] (A B : E.Sub ι), Keeps l y m (c A) (c B)) (h : ∀ (r) (a : Fin r → Λ) R, Keeps l y m (.pi (coord <| a ·)) (c R))
    (f : GaussianFoundations.Mat ι κ) (B) (p : 0 < ε) : ∃ t > 0, ∀ᶠ i in l, rk (Lin.Sub.map f B) - ε ≤ test (t * m i) f (y i B) := by
  by_contra! bad
  obtain ⟨𝒲, le, bad⟩ : ∃ 𝒲 : Ultrafilter (ℕ × I), ↑𝒲 ≤ (atTop : Filter ℕ) ×ˢ l ∧
      ∀ᶠ j : ℕ × I in 𝒲, test ((j.1 + 1) * (j.1 + 1) * m j.2) f (y j.2 B) < rk (Lin.Sub.map f B) - ε := by
    have : ∃ᶠ j : ℕ × I in atTop.curry l, test ((j.1 + 1) * (j.1 + 1) * m j.2) f (y j.2 B) < rk (Lin.Sub.map f B) - ε :=
      (frequently_curry_iff _).2 (.of_forall fun k => bad ((k + 1) * (k + 1)) (by positivity))
    have := frequently_iff_neBot.1 (this.filter_mono curry_le_prod)
    obtain ⟨𝒲, le⟩ := exists_ultrafilter_iff.2 this
    exact ⟨𝒲, le.trans inf_le_left, le_principal_iff.1 (le.trans inf_le_right)⟩
  have : Unbounded (𝒲 : Filter (ℕ × I)) := ⟨_, tendsto_fst.mono_left le⟩
  have z (j : ℕ × I) : 0 < (j.1 + 1) * m j.2 := mul_pos (by positivity) (pos _)
  have big (θ : ℝ) : ∀ᶠ j : ℕ × I in 𝒲, θ ≤ j.1 + 1 :=
    ((tendsto_natCast_atTop_atTop.comp (tendsto_fst.mono_left le)).eventually_ge_atTop θ).mono fun _ l => l.trans (by simp)
  obtain ⟨V, -⟩ := exists_valuedProd 𝒲 (fun _ => K) (.of_forall z)
  obtain ⟨x, e⟩ : ∃ x : Galois.Point F V.K, ∀ {ι : Type} [Finite ι] (X : F.Sub ι), x X = V.lim fun j => y j.2 X :=
    ⟨V.point.comp (Point.ulim 𝒲 fun j => y j.2), fun _ => rfl⟩
  have key {ι : Type} [Finite ι] {A B : F.Sub ι} (h : Keeps l y m A B) : exc A B ≤ exc (x A) (x B) := le_of_forall_sub_le fun ε p => by
    obtain ⟨θ, p, h⟩ := h ε p
    rw [e, e]
    refine (ge_of_tendsto (V.tendsto_excMod_lim (.of_forall z) _ _ one_pos) ?_).trans (reducedExcess_le_excess _ _ one_pos)
    filter_upwards [big θ, (tendsto_snd.mono_left le).eventually h] with j l h
    exact h.trans (excMod_mono _ _ (by rw [one_mul]; exact mul_le_mul_of_nonneg_right l (pos _).le) (mul_pos p (pos _)))
  let j := (x.toPPoint c.range).toPartialFieldEmb <| by
    rintro ι _ _ _ ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩
    simpa [exc, x.rk_eq] using key (const X Y)
  have full := Sheets.Tight.map_of_sameType x (j := j) (A := coord) (.of_pi (by
    rintro r g a _ ⟨R, -, rfl⟩
    choose b eq using fun i => move (g i) (a i)
    have := key (h r b R)
    simp only [← x.map_perm, ← Lax.map_pi, ← eq]
    refine le_antisymm ?_ ((x.rk_eq _).ge.trans (rk_mono (le_inf (x.mono inf_le_left) (x.mono inf_le_right))))
    rwa [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, x.rk_eq, sub_le_sub_iff_left] at this)) (fun _ => rfl) f (X := B) (gen.ge trivial)
  obtain ⟨C, q, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_test_atTop f (x B)).eventually_const_lt ((sub_lt_self _ p).trans_le full))).exists
  rw [e] at lt
  obtain ⟨j, a, b, l⟩ := (((V.tendsto_test f _ q).eventually_const_le lt).and (bad.and (big C))).exists
  exact b.not_ge (a.trans (test_mono _ _ (by rw [mul_assoc _ _ (m _)]; exact mul_le_mul_of_nonneg_right l (z j).le) (mul_pos q (z j))))

theorem abs_expect_sub {N : ℕ} [NeZero N] {f : Fin N → ℝ} {a : ℝ} (h : 𝔼 b, |f b - a| ≤ ε) : |𝔼 b, f b - a| ≤ ε :=
  le_trans (by simpa [Finset.expect_sub_distrib] using Finset.abs_expect_le .univ (f · - a)) h

theorem exists_depth [IsRich E] [CompactSpace Q] {𝒢 : Gauss K Q P c} (s : Sampled coord fun _ : Unit => 𝒢) (l : α → Λ) (R) (p : 0 < ε) :
    ∃ θ > 0, ∀ᶠ y in 𝒢.mean.ae, exc (.pi (coord <| l ·)) (c R) - ε ≤ excMod θ (𝒢.val y (.pi (coord <| l ·))) (𝒢.emb R) := by
  refine ((eventually_gt_atTop 0).and (eventually_curry_iff.1 (eventually_of_local (l := atTop.curry 𝒢.mean.ae) (fun j : ℝ × P => 𝒢.pos j.2)
    (p := fun j => exc (.pi (coord <| l ·)) (c R) - ε ≤ excMod j.1 (𝒢.val j.2 (.pi (coord <| l ·))) (𝒢.emb R)) fun q => ?_))).exists
  have z : 0 < ε / 4 := by positivity
  obtain ⟨Ω, _, _, a, b, free⟩ := s.exists_free q (.id E)
  obtain ⟨N, A, near, V, m, close⟩ := s.exists_list (e := fun _ => 𝒢.emb) (j := .id E) (fun _ => rfl) free q l ![R, ⊤] z one_pos
  refine ⟨V, m, eventually_curry_iff.2 ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_all.2 fun n => (tendsto_excMod_atTop (𝒢.emb (A n)) (𝒢.emb R)).eventually_const_le (sub_lt_self _ z)] with θ one deep
  filter_upwards [eventually_inf_principal.1 (close () θ one (sub (𝒢.emb R)))] with y h m
  generalize Lin.Sub.pi (coord <| l ·) = B at *
  have : exc B (c R) - 3 * (ε / 4) ≤ 𝔼 n, mark θ (𝒢.emb (A n)) (sub (𝒢.emb R)) := Finset.le_expect Finset.univ_nonempty fun n _ => le_trans (by
    have e (X) : exc (a X) (b B) = exc (c X) B := by rw [← b.excess_hom_eq, free.agree]; rfl
    have x := abs_lt.1 (near n 0); have y := abs_lt.1 (near n 1)
    simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Lax.map_top, excess_of_ge₂ le_top, rk_top] at x y
    rw [Emb.excess_hom_eq]; linarith [excess_swap₂ (A n) R, excess_swap₂ B (c R), c.rk_eq R, b.rk_eq B, x.1, x.2, y.1, y.2]) (deep n)
  exact le_trans (b := mark θ (𝒢.val y B) (sub (𝒢.emb R))) (by linarith [(abs_le.1 (abs_expect_sub (h m))).2]) le_rfl

end SteinbergForms.Canonical.Folding
