import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.BallIdeals
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.BallIdeals

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Nagata Finset SubsystemClass
variable {A₀ A : Multi} {n q : ℕ} [NeZero n] {u : ℕ → ℕ} {B : Ball} {Y : Type} [Finite Y] [Nonempty Y] {O : Origins₃ A₀} {s : Fin q → Finset (Fin n)} {t : Y → Fin q → ℕ}

theorem whole_crowd₃ (O : Origins₃ A) {t : Fin q → ℕ} (first : ∀ a, t a ≠ 0 → s a = {0}) (i) : (O.crowd u B s t i).whole =
    (Fun.value _ (0 : Fin n)).sysMap ((Fun.map (A.diag (nestedTupleUltrafilter n q)).emb).sysMap ((O.of (0 : Fin n)).prod B.members)) ^ ((∑ a, t a) * u i) := by
  rw [Origins₃.crowd, Finset.prod_apply, sum_mul, ← prod_pow_eq_pow_sum]
  refine (map_prod (⟨⟨whole, by simp [one_def, Sys.one_def]⟩, whole_mul⟩ : SubsystemClass _ →* Sys _) ..).trans (prod_congr rfl fun a _ => ?_)
  by_cases z : t a = 0
  · simp [z, one_def, Sys.one_def]
  · change whole _ = _
    rw [first a z, Origins₃.idealAt_singleton, SitedFieldEmbedding.whole_subsystemMap, (O.of (0 : Fin n)).whole_hamming₄ (A.pointAt 0 a), Multi.toHom_pointAt, map_pow]; rfl

theorem nonempty_sections₃ (h : O.Small B) (pos : ∀ i, 0 < u i) (top : Tendsto u 𝒩 atTop) (base : A₀.Hom A) {l : Fin q → ℕ} {X : Y → ℕ → SubsystemClass (MultiSurfaceFunctions n (A.upow (nestedTupleUltrafilter n q)).k)} {W ρ ν}
    {η Λ : ℝ} (mem : ∀ a, 0 ∈ s a) (first : ∀ y a, t y a ≠ 0 → s a = {0}) (sum : ∀ y y', ∑ a, t y a = ∑ a, t y' a) : letI 𝓕 := (A.upow (nestedTupleUltrafilter n q)).scaled u n
    letI K (y) := (O.map base).crowd u B s (l + t y)
    (∀ y, IsPart 𝓕 (X y)) → (∀ y i, (X y i).whole = W i) → (∀ y, localShare 𝓕 (K y) (X y) + (1 - limShare 𝓕 (X y)) • divisor 𝓕 (K y) ≤ ρ) →
    (∀ y, NS.cls 𝓕 W - divisor 𝓕 (K y) + (ρ + ρ) ≤ ν y) → (∀ᶠ i in 𝒩, ∃ X, ∃ μ ∈ Set.Icc 1 Λ, Label.Absorbs (𝓕.const i) (𝓕.field i) η μ X (W i)) →
    Nonempty (Sections₃ O base u B s t ν η Λ) := by
  intro x whole near le smooth
  let 𝓕 := (A.upow (nestedTupleUltrafilter n q)).scaled u n
  let g := base.upow (nestedTupleUltrafilter n q)
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have old := h.isIdeal_crowd pos top mem
  have new := (h.map base).isIdeal_crowd pos top mem
  have div := (h.map base).divisor_crowd pos top mem
  have same (y i) : (O.crowd u B s (t y) i).whole = (O.crowd u B s (t y₀) i).whole := by rw [whole_crowd₃ O (first y), whole_crowd₃ O (first y₀), sum y y₀]
  obtain ⟨L, -, eL, hL⟩ := exists_ideals (fun y => (old (t y)).1) (old (t y₀)).whole same Set.countable_empty
  obtain ⟨S, apart, eS, hS⟩ := exists_ideals x (funext (whole y₀) ▸ (x y₀).whole : (𝓕).Rational W) whole L.countable
  have label (y) := g.carriesParts.isIdeal (L.isIdeal y)
  have zero (y) : localShare 𝓕 ((O.map base).crowd u B s (t y)) (g.parts (L.part y)) ≤ 0 := by
    have ideal (a) := (h.map base).isIdeal_at pos top ⟨0, mem a⟩ a (t y a)
    refine ((hL y).2 g (new _)).trans ?_
    rw [(old _).share, sub_self, zero_smul, add_zero, O.crowd_map]
    refine (localShare_prod_prod (fun a _ => ideal a) fun a _ => (ideal a).1).trans (sum_nonpos fun a _ => ?_)
    obtain z | p := (t y a).eq_zero_or_pos
    · exact (localShare_le_divisor (ideal a) (ideal a).1).trans_eq (by simp [z])
    · rw [first y a p.ne']; exact (h.map base).localShare_at pos top 0 a p
  have divL (y) : divisor 𝓕 (g.parts (L.part y)) = divisor 𝓕 ((O.map base).crowd u B s (t y)) := le_antisymm
    (divisor_anti (new _).1 (label y).1 (O.crowd_map base s (t y) ▸ (hL y).1.mono fun _ l => SitedFieldEmbedding.subsystemMap_mono _ l))
    ((divisor_le_add (new _) (label y)).trans (add_le_of_nonpos_right (zero y)))
  let V (i) := g.sys (sys (L.whole i) (L.kernel i))
  have clsL (y) : NS.cls 𝓕 (fun i => g.sys (L.sys y i)) = NS.cls 𝓕 V - ∑ a, (t y a : ℝ) • (O.map base).ballAt u B s a := by
    rw [← div, ← divL, (label y).divisor_eq]; simp [V, Ideals.part, Ideals.sys, Multi.Hom.parts, Multi.Hom.sys, 𝓕]
  have fixed := (O.of (0 : Fin n)).fixed_prod B.members
  refine ⟨L, fun y => (clsL y).trans ?_, fun y j p => Multi.fibre_eq_zero pos fun k => ?_, S, apart, fun y y' => ?_, (smooth.and eS).mono fun _ e => e.2 ▸ e.1⟩
  · have f := ((O.map base).of (0 : Fin n)).fixed_prod B.members
    have f' := Balls.fixed_map ((A.diag (nestedTupleUltrafilter n q)).ground (0 : Fin n)) f
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, ← Nat.cast_sum, Origins₃.whole, sum_singleton]
    rw [Multi.Hom.numericalMap_pullback pos top _ _ (subset_closure ⟨_, rfl⟩)]
    erw [← Balls.cls_map ((A.diag (nestedTupleUltrafilter n q)).ground (0 : Fin n)) f]
    rw [Multi.pullback_cls pos f', ← NS.cls_pow (rational_line (Multi.fixed_value f') u)]
    refine congr(NS.mk $(Varieties.cls_congr (eL.mono fun i e => ?_)) - _)
    obtain ⟨N, D, eq⟩ := ((O.of (0 : Fin n)).prod B.members).exists_rep
    have comm (Z : (Fun A₀.k).Sub Unit) : Fun.map g.emb (Fun.map (A₀.diag (nestedTupleUltrafilter n q)).emb Z) = Fun.map (A.diag (nestedTupleUltrafilter n q)).emb (Fun.map base.emb Z) := by
      have := congr(Fun.map $(show g.emb.comp (A₀.diag _).emb = (A.diag (nestedTupleUltrafilter n q)).emb.comp base.emb by simp [g]))
      rw [Balls.map_comp (L := (A₀.upow (nestedTupleUltrafilter n q)).ground 0) (M := (A.upow (nestedTupleUltrafilter n q)).ground 0) g.emb,
        Balls.map_comp (L := A.ground 0) (M := (A.upow (nestedTupleUltrafilter n q)).ground 0) (A.diag (nestedTupleUltrafilter n q)).emb] at this
      exact congr($this Z)
    simp only [V]; rw [e]
    simp only [← same y, whole_crowd₃ O (first y), Pi.pow_apply, ← pow_mul', Multi.Hom.sys, map_pow, Origin₃.prod_map, ← eq, SitedFieldEmbedding.sysMap_sys, MultiSurfaceFunctions.map_value, comm,
      Multi.Hom.ground_emb]
  · have r := rational_pow top (Balls.fixed_map ((A₀.diag (nestedTupleUltrafilter n q)).ground (0 : Fin n)) fixed) |>.pow (∑ a, t y₀ a)
    have z := ((A₀.upow (nestedTupleUltrafilter n q)).pull u (0 : Fin n)).other r (i := (j, k)) fun _ e => p.ne congr(($e).1.1)
    have le := NS.degree_mono (j, k) (sub_nonneg.1 ((divisor_nonneg (L.isIdeal y).1).trans_eq (L.isIdeal y).divisor_eq))
    have sub := (L.isIdeal y).sub
    simp only [NS.degree_mk, Ideals.part, sub_subsystemClassMk, whole_subsystemClassMk] at le sub
    rw [← Varieties.degree_cls (((A₀.upow (nestedTupleUltrafilter n q)).pull u (0 : Fin n)).rational r)] at z
    refine le_antisymm ((Varieties.degree_cls sub _).ge.trans (le.trans_eq (.trans ?_ z))) (Varieties.deg_nonneg ..)
    exact congrArg _ (Varieties.cls_congr (eL.mono fun i e => by simp only [e, whole_crowd₃ O (first y₀), Pi.pow_apply, ← pow_mul', map_pow, Multi.Hom.ground_emb]))
  let b := MultiSurfaceFunctions.map n g.emb
  let Z (y y' i) := S.source y i ⊓ b (L.source y' i)
  let T (C : ℕ → _) (i) := subsystemClassMk (C i) (S.whole i ⊓ b (L.whole i)) (S.kernel i ⊔ b (L.kernel i))
  have eq (y y') : S.part y * g.parts (L.part y') = T (Z y y') := funext fun i => by
    have off {C : (MultiSurfaceFunctions n (A₀.upow (nestedTupleUltrafilter n q)).k).Sub Unit} (o : On L.sites C) : On S.sitesᶜ (b C) := b.on (On.compl o apart.symm)
    simp only [Pi.mul_apply, Ideals.part, Multi.Hom.parts, SitedFieldEmbedding.subsystemMap_subsys]
    exact subsystemClassMk_mul ((S.on i).2.2 y) (S.on i).2.1 (S.on i).1 (off ((L.on i).2.2 y')) (off (L.on i).2.1) (off (L.on i).1)
  have ideal (y y') : IsIdeal 𝓕 (T (Z y y')) := eq y y' ▸ (S.isIdeal y).mul (label y')
  have share (y y') : localShare 𝓕 ((O.map base).crowd u B s (l + t y + t y')) (T (Z y y')) ≤ ρ :=
    (localShare_anti ((new _).mul (new _)) (new _) (.of_forall (Origins₃.crowd_mul_le _ s _ _)) (ideal y y').1).trans <| eq y y' ▸
      (localShare_mul_mul (new _) (new _) (S.isIdeal y).1 (label y').1).trans (add_le_of_le_of_nonpos
        (le_trans (by simpa using (hS y).2 (Multi.id _) (new (l + t y))) (near y)) (zero y'))
  have both : IsIdeal 𝓕 (T fun i => Z y y' i ⊔ Z y' y i) := (ideal y y').mono (((ideal y y').isOver.and (ideal y' y).isOver).mono fun _ o => o.1.sup o.2)
    (.of_forall fun _ => subsystemClassMk_le le_sup_left)
  have key := (divisor_le_add (new (l + t y + t y')) both).trans (add_le_add le_rfl <|
    (localShare_sup_le (new _) (ideal y y').1 (ideal y' y).1).trans (add_le_add (share y y') (add_right_comm l _ _ ▸ share y' y)))
  have total : NS.cls 𝓕 (fun i => (T (fun i => Z y y' i ⊔ Z y' y i) i).whole) = NS.cls 𝓕 W + NS.cls 𝓕 V := by
    rw [← NS.cls_mul (funext (whole y₀) ▸ (x y₀).whole) (g.carriesParts.rational L.rational)]
    exact congrArg NS.mk (Varieties.cls_congr (𝓕 := 𝓕) (eS.mono fun i e => by simpa [T, Ideals.part, e, Multi.Hom.parts] using congr(($(eq y y') i).whole).symm))
  rw [both.divisor_eq, total, div] at key
  replace le := le y
  rw [div] at le
  simp only [T, sub_subsystemClassMk, Pi.add_apply, Nat.cast_add, add_smul, sum_add_distrib] at key le
  refine le_trans ?_ (add_le_add (clsL y').ge le)
  rw [← sub_nonneg] at key ⊢
  exact key.trans_eq (by simp only [𝓕, Z, b, g]; abel)

end RankTwoForms.Hybrid
