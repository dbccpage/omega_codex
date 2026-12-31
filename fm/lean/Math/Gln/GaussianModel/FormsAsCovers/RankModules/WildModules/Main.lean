import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.TestComparison
import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.Main
import Gln.GaussianModel.FormsAsCovers.RankModules.GradingPerturbation

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

namespace Kron
variable {k N L : Lin} [Tensor k] [Complete k] [Products k] [Sited N] [Tensor L] [Complete L] [Products L] {ι : Type} {M : Kron k ι} {S : Set Site}
  {d : Op k} {C γ η α : ℝ}

theorem tilt_inf_spectator (j : SitedFieldEmbedding k L) {X Z : L.Sub Unit} (l : M.sites ⊆ S) (x : On S X) (z : On Sᶜ Z) : M.tilt j (X ⊓ Z) = M.tilt j X * rk Z := by
  have e {a} (m : a ∈ own M.toMod) : rk (img (up j a) (X ⊓ Z)) = rk (img (up j a) X) * rk Z := by
    have l := (up j).lies_iff.2 (Lies.mono m.2 l)
    have := Op.lies_iff.1 l
    rw [Stable.img_inf l x z, Indep.rk_inf ⟨S, by unfold img; in_class, z⟩]
  rw [tilt, tilt, e M.p_mem, e M.q_mem]; ring

theorem sum_irregularity_le {j : SitedFieldEmbedding k L} {X : ℕ → L.Sub Unit} {Z} {n : ℕ} (m : d ∈ M.ring) (l : Lies (M.sites ∪ M.spare) d) (z : d * d = 0) (cp : 0 ≤ C)
    (ep : 0 ≤ η) (pure : ∀ Y, M.Rational Y → irregularity d ⊥ Y ≤ C * (M.tilt j (j Y) + γ)) (small : (n + 1) * γ ≤ η) (w : ∀ i, M.IsWild j (X i))
    (o : On (M.sites ∪ M.spare)ᶜ Z) (le : ∀ i, X i ≤ Z) (tight : ∀ i, (n + 1) * M.tilt j (X i) ≤ η * rk Z) :
    ∑ i ∈ .range n, irregularity (up j d) (X i) (X (i + 1)) ≤ 4 * C * η * rk Z := by
  have := rk_nonneg Z
  have b i : irregularity (up j d) ⊥ (X i) ≤ 2 * C * η * rk Z / (n + 1) := (le_div_iff₀ (by positivity)).2 <| by
    linear_combination (n + 1) * (w i).irregularity_le_mul m l pure o (le i) + C * tight i + C * rk Z * small
  grw [Finset.sum_le_sum fun i _ => (irregularity_le (by rw [← map_mul, z, map_zero]) ..).trans (add_le_add (b i) (b _)), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← add_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [show 0 ≤ C * η * rk Z by positivity]

theorem HasStableTests.isGain {j : SitedFieldEmbedding k N} {t P} (h : M.HasStableTests j d t γ η α) (w : M.IsWild j P) (sub : M.sites ∪ M.spare ⊆ S) (o : On S P) (acts : Acts j) :
    IsGain S fun Z Z' => M.growth j (P ⊓ Z) - M.growth j (P ⊓ Z') - t (P ⊓ Z) (P ⊓ Z') := by
  have v {Z} (z : On Sᶜ Z) := w.inf (.value acts (On.mono z (Set.compl_subset_compl.2 sub)))
  refine ⟨⟨4 + γ, fun {Z Z'} z z' l => ?_⟩, fun x y z l m => by linarith [h.add (v x) (v y) (v z) (inf_le_inf_left _ l) (inf_le_inf_left _ m)]⟩
  have e a : 0 ≤ rk (img a (P ⊓ Z')) - rk (img a (P ⊓ Z)) ∧ rk (img a (P ⊓ Z')) - rk (img a (P ⊓ Z)) ≤ rk Z' - rk Z := by
    rw [← excess_of_ge₂ l, ← excess_of_ge₂ (img_mono (inf_le_inf_left _ l))]
    exact ⟨exc_nonneg .., by grw [Stable.exc_img_img_le, excess_inf_inf, excess_self₃, zero_add]⟩
  obtain ⟨p, p'⟩ := e (M.p.map j.toHom); obtain ⟨q, q'⟩ := e (M.q.map j.toHom)
  obtain ⟨r, r'⟩ := abs_le.1 (h.bound w ⟨l, S, sub, o, z, z'⟩)
  rw [abs_le, growth, growth]; constructor <;> linarith [mul_nonneg M.l_mem.1 p, mul_le_mul_of_nonneg_right M.l_mem.2 p]

end Kron

theorem twin_pieces (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] {C η : ℝ} (cp : 0 ≤ C) (pos : 0 < η) :
    ∃ γ > 0, ∀ ζ ≥ 0, ∃ depth, ∀ {k N : Lin} [Tensor k] [Complete k] [Products k] [Sited N] (_ : Emb k₀ k) (j : SitedFieldEmbedding k N), SeparablyClosed k → Acts j → j.range.Swaps ⊤ →
      ∀ (M : Kron k ι) {d : Op k} {t : N.Sub Unit → N.Sub Unit → ℝ} {α β : ℝ}, d ∈ M.ring → Lies (M.sites ∪ M.spare) d → d * d = 0 →
      M.growth j ⊤ ≤ γ → (∀ Y, M.Rational Y → -γ ≤ M.growth j (j Y) ∧ irregularity d ⊥ Y ≤ C * (M.growth j (j Y) + γ)) →
      M.HasStableTests j d t γ η α → 0 ≤ α → 0 ≤ β →
      (∀ Y Z Z', M.Twin depth ζ Y → M.IsWild j (j Y) → M.growth j (j Y) ≤ γ + ζ → M.IsPiece (j Y) Z Z' →
        0 ≤ (M.growth j (j Y) + β) * (rk Z' - rk Z) + t (j Y ⊓ Z) (j Y ⊓ Z')) →
      ∀ P, M.IsWild j P → -β - α - ζ ≤ M.growth j P + t ⊥ P := by
  obtain ⟨ε, ep, less⟩ := exists_pos_mul_lt pos (4 * C + 1)
  obtain ⟨γ, gp, H⟩ := exists_rational_steps k₀ ι ep
  refine ⟨γ, gp, fun ζ slack => (H ζ slack).imp fun depth H {k N} _ _ _ _ e j closed acts swaps M d t α β md ld zd top pure robust ap bp rat P w => ?_⟩
  refine le_of_not_gt fun bad => ?_
  obtain ⟨c, lo, hi⟩ := exists_between (show α + β + ζ < -M.growth j P - t ⊥ P by linarith)
  obtain ⟨U, cU, dU, oP, keeps⟩ := id w
  have sub : M.sites ∪ M.spare ⊆ M.sites ∪ M.spare ∪ U := Set.subset_union_left
  have cR := (M.countable.union M.spare_countable).union cU
  have oR := On.mono oP (Set.union_subset_union_left U (Set.subset_union_left (t := M.spare)))
  obtain ⟨Δ⟩ := (robust.isGain w sub oR acts).nonempty_degeneration cR acts swaps
  have far := On.mono oR Δ.disjoint.subset_compl_right
  have large {V Z} (o : ∀ i, On (M.sites ∪ M.spare ∪ U)ᶜ ((Δ.Q i).raise (V i))) (lim : Δ.Λ.lim V = Δ.e Z) (p : 0 < rk Z) :
      ∀ᶠ i in Δ.𝒰, ∃ g : Laurent.Sym, (∀ s ∈ M.sites ∪ M.spare, g s = s) ∧ c * ((Δ.Q i).size * rk (V i)) <
        M.growth j (P ⊓ (Δ.Q i).bot) - M.growth j (P ⊓ (Δ.Q i).raise (V i)) - t (perm g (P ⊓ (Δ.Q i).bot)) (perm g (P ⊓ (Δ.Q i).raise (V i))) := by
    filter_upwards [Δ.large (c := c) o (ne_of_apply_ne rk (by rw [lim, Emb.rk_eq, rk_bot]; exact p.ne')) (by simpa [Kron.growth] using hi)] with i ⟨g, f, h⟩
    have e Z : P ⊓ perm g Z = perm g (P ⊓ Z) := by rw [Hom.map_inf, On.fixed oR f]
    exact ⟨g, fun s m => f s (sub m), by simpa only [e, Kron.growth_moved fun s m => f s (sub m)] using h⟩
  have tight : M.tilt Δ.emb (Δ.φ P ⊓ ⊤) ≤ γ := by
    have o {Z : N.Sub Unit} (o : On Δ.sites Z) := On.compl o Δ.disjoint
    refine le_of_tendsto (Δ.tendsto_growth (V := fun _ => ⊤) acts sub w far (by simp)) ?_
    filter_upwards [large (V := fun _ => ⊤) (Z := ⊤) (fun i => by simpa using o (Δ.on_top i)) (by simp) (by simp)] with i ⟨g, f, h⟩
    have := (abs_le.1 ((robust.moved ld f).bound w ⟨(Δ.Q i).lt.le, _, sub, oR, o (Δ.on_bot i), o (Δ.on_top i)⟩)).1
    rw [div_le_iff₀ (Δ.Q i).size_pos]
    simp only [show (Δ.Q i).raise ⊤ = (Δ.Q i).top by simp, show rk (⊤ : (Δ.Q i).lin.Sub Unit) = 1 by simp] at h ⊢
    linarith [mul_pos (show 0 < c by linarith) (Δ.Q i).size_pos, show γ * (Δ.Q i).size = γ * (rk (Δ.Q i).top - rk (Δ.Q i).bot) from rfl]
  have d₁ := Set.disjoint_left.1 M.disjoint; have d₂ := Set.disjoint_right.1 dU; have d₃ := Set.disjoint_right.1 Δ.disjoint
  have same := M.tilt_eq_growth' j Δ.emb
  obtain ⟨T, Y, n, D, D', Z, Z', cT, dT, y, oY, kY, equal, ch, ch', oZ, oZ', ⟨S, sY, sZ⟩, zp, zz, small, steps, steps', iso⟩ :=
    H e Δ.emb closed (M.enlarge cU Δ.countable (by clear * - d₁ d₂ d₃; grind)) (Δ.φ P) (fun Y h => (pure Y h.of_enlarge).1.trans (same Y).ge)
      (show M.tilt Δ.emb ⊤ ≤ γ by simpa using (same ⊤).trans_le (by simpa using top))
      ⟨Δ.φ_on oP, fun m => (Δ.img_φ ..).trans (Δ.φ.mono (keeps _ ⟨m.1, Lies.mono m.2 (by clear * - d₂; grind)⟩))⟩
      (show M.tilt Δ.emb _ ≤ γ by simpa using tight)
  have d₄ : ∀ ⦃s⦄, s ∈ T → s ∉ (M.sites ∪ U) ∪ (M.spare ∪ Δ.sites) := Set.disjoint_right.1 dT
  have wild {N : Lin} [Sited N] (j : SitedFieldEmbedding k N) {X} (o : On (M.sites ∪ U ∪ T) X) (h : ∀ a ∈ off (M.pad cU).ring T, Keeps a X) : M.IsWild j (j X) :=
    .rational (cU.union cT) (by clear * - d₂ d₄; grind) (Set.union_assoc .. ▸ o) fun a m =>
      h a ⟨⟨m.1, Lies.mono m.2 fun _ n => .inr fun m => n (.inl m)⟩, Lies.mono m.2 fun _ n m => n (.inr m)⟩
  have away {X : k.Sub Unit} (o : On (M.sites ∪ U ∪ T) X) : On Δ.sitesᶜ (j X) := j.on (On.mono o (by clear * - d₃ d₄; grind))
  obtain ⟨V, oV, lim⟩ := Δ.lift cR Δ.disjoint (On.mono oZ (by clear * - d₄; grind))
  obtain ⟨V', oV', lim'⟩ := Δ.lift (S := M.sites ∪ M.spare ∪ (M.sites ∪ U ∪ T) ∩ S)
    ((M.countable.union M.spare_countable).union (((M.countable.union cU).union cT).mono Set.inter_subset_left))
    (by clear * - d₃ d₄; grind) (On.mono (On.inter oZ' sZ) (by clear * - d₄; grind))
  let s : Δ.Side M n := ⟨P, w, far, (j <| D ·), fun _ _ l => j.mono (ch.mono l), by simp [ch.zero], by simp [ch.last], fun l => wild j (ch.lies l) (ch.keeps l),
    fun l => away (ch.lies l), Z, V, fun i => On.mono (oV i) (Set.compl_subset_compl.2 sub), lim⟩
  let s' : Δ.Side M n := ⟨j Y, wild j oY kY, away oY, (j <| D' ·), fun _ _ l => j.mono (ch'.mono l), by simp [ch'.zero], by simp [ch'.last],
    fun l => wild j (ch'.lies l) (ch'.keeps l), fun l => away (ch'.lies l), Z', V', fun i => On.mono (oV' i) (Set.compl_subset_compl.2 Set.subset_union_left), lim'⟩
  have e₁ : s.step = fun l => Δ.φ P ⊓ Z ⊓ Δ.emb (D l) := funext fun _ => congrArg _ (Δ.φ_emb _)
  have e₂ : s'.step = fun l => Δ.emb Y ⊓ Z' ⊓ Δ.emb (D' l) := funext fun _ => by simp only [Degeneration.Side.step, s', Δ.φ_emb]
  have outside : T ⊆ (M.sites ∪ M.spare)ᶜ := by clear * - d₄; grind
  have value {Z} (o : On T Z) : M.IsWild Δ.emb Z := .value (fun _ _ _ _ _ _ => rk_tens) (On.mono o outside)
  have w₁ l : M.IsWild Δ.emb (Δ.φ P ⊓ Z ⊓ Δ.emb (D l)) :=
    .inf (.inf ⟨U, cU, dU, Δ.φ_on oP, fun a m => (Δ.img_φ ..).trans (Δ.φ.mono (keeps a m))⟩ (value oZ)) (wild _ (ch.lies l) (ch.keeps l))
  have w₂ l := ((wild Δ.emb oY kY).inf (value oZ')).inf (wild _ (ch'.lies l) (ch'.keeps l))
  have bound : ε * rk Z ≤ (4 * C + 1) * ε * rk Z ∧ 4 * C * ε * rk Z ≤ (4 * C + 1) * ε * rk Z :=
    ⟨by linarith [show 0 ≤ C * ε * rk Z by positivity], by linarith [mul_pos ep zp]⟩
  obtain ⟨Θ, rel⟩ := (iso.mono bound.1).relates (fun x l => (w₁ l).keeps (M.letter_mem x) (M.letter_lies x))
    fun x l => (w₂ l).keeps (M.letter_mem x) (M.letter_lies x)
  have reg {X Z} := Kron.sum_irregularity_le (X := X) (Z := Z) md ld zd cp ep.le (fun Y h => same Y ▸ (pure Y h).2) small
  have compare := s.eventually_le acts sub s' robust md ld zp pos.le (mul_lt_mul_of_pos_right less zp) (Θ := Θ) (by rwa [e₁, e₂])
    (by rw [e₁]; exact (reg w₁ (On.mono oZ outside) (fun _ => inf_le_left.trans inf_le_right) steps).trans bound.2)
    (by rw [e₂]; exact (reg w₂ (On.mono oZ' outside) (fun _ => inf_le_left.trans inf_le_right) (zz ▸ steps')).trans (zz ▸ bound.2))
  have z := Δ.Λ.tendsto_rk V; have z' := Δ.Λ.tendsto_rk V'
  simp only [lim, lim', Emb.rk_eq, zz] at z z'
  have := le_of_tendsto_of_tendsto (Δ.tendsto_growth acts sub w far lim)
    ((((z.max z').const_mul α).add (z'.const_mul (M.growth j (j Y) + β))).sub (z.const_mul c)) <| by
      filter_upwards [compare, large oV lim zp] with i compare ⟨g, f, h⟩
      have e := Kron.growth_moved (j := j) f (j Y)
      have := rat (perm g Y) (perm g (Δ.Q i).bot) (perm g ((Δ.Q i).raise (V' i))) 
        ⟨fun z => (y.1 z).of_enlarge.moved f, fun z => let ⟨X, x, near⟩ := y.2 z;
          ⟨perm g X, x.map (perm g).toHom fun a m => shared_ring M.toMod (fun s m => f s (.inl m)) a m.1, by simpa using near⟩⟩
      simp only [j.map_perm, e, Emb.rk_eq, ← Hom.map_inf, Subquot.rk_raise, Nat.card_unique, Nat.cast_one] at this
      have := this ((wild j oY kY).moved f) ((same Y).ge.trans (equal.trans (show M.tilt Δ.emb _ + ζ ≤ γ + ζ by simpa using tight))) <| .moved f
        ⟨by simpa using (Δ.Q i).le_raise (V' i), _, Set.subset_union_left, j.on (On.inr (On.inter oY sY)),
          On.mono (Δ.on_bot i) (show _ ⊆ (M.sites ∪ M.spare ∪ (M.sites ∪ U ∪ T) ∩ S)ᶜ by clear * - d₃ d₄; grind), oV' i⟩
      rw [div_le_iff₀ (Δ.Q i).size_pos]
      have compare := compare g f
      dsimp only [s, s'] at compare
      linarith
  rw [Kron.tilt_inf_spectator _ Set.subset_union_left (Δ.φ_on oP) (On.mono oZ (by clear * - d₄; grind)), ← same,
    max_self] at this
  linarith [mul_lt_mul_of_pos_right lo zp, mul_le_mul_of_nonneg_right (show M.tilt Δ.emb (Δ.emb Y) ≤ M.tilt Δ.emb (Δ.φ P) + ζ from equal) zp.le]

theorem wild_pieces (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] {C η : ℝ} (cp : 0 ≤ C) (pos : 0 < η) :
    ∃ γ > 0, ∀ {k N : Lin} [Tensor k] [Complete k] [Products k] [Sited N] (_ : Emb k₀ k) (j : SitedFieldEmbedding k N), SeparablyClosed k → Acts j → j.range.Swaps ⊤ →
      ∀ (M : Kron k ι) {d : Op k} {t : N.Sub Unit → N.Sub Unit → ℝ} {α β : ℝ}, d ∈ M.ring → Lies (M.sites ∪ M.spare) d → d * d = 0 →
      M.growth j ⊤ ≤ γ → (∀ Y, M.Rational Y → -γ ≤ M.growth j (j Y) ∧ irregularity d ⊥ Y ≤ C * (M.growth j (j Y) + γ)) →
      M.HasStableTests j d t γ η α → 0 ≤ α → 0 ≤ β →
      (∀ Y Z Z', M.Rational Y → M.IsWild j (j Y) → M.growth j (j Y) ≤ γ → M.IsPiece (j Y) Z Z' →
        0 ≤ (M.growth j (j Y) + β) * (rk Z' - rk Z) + t (j Y ⊓ Z) (j Y ⊓ Z')) →
      ∀ P, M.IsWild j P → -β - α ≤ M.growth j P + t ⊥ P := by
  obtain ⟨γ, p, H⟩ := twin_pieces k₀ ι cp pos
  obtain ⟨c, H⟩ := H 0 le_rfl
  simp only [Kron.Twin, lt_irrefl, false_imp_iff, true_imp_iff, and_true, add_zero, sub_zero] at H
  exact ⟨γ, p, H⟩

end FormsAsCovers.Labels
