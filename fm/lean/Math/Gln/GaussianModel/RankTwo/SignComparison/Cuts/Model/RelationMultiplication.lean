import Gln.GaussianModel.RankTwo.Descent.Modules.Generation
import Gln.GaussianModel.RankTwo.Descent.Frames.RoofEmbedding

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

theorem Flat.excess_mul_le₂ {L : Lin} [Sited L] {S : Set Site} {Q N Z A B U V G : L.Sub Unit} (q : Flat Q) (n : Flat N) (b : Flat B) (u : Flat U) (v : Flat V)
    (l : Q ≤ N) (z : Z ≤ N) (le : U ≤ G) (oq : On S Q) (on : On S N) (oz : On S Z) (oa : On S A) (ob : On Sᶜ B) (ou : On Sᶜ U) (ov : On Sᶜ V) (og : On Sᶜ G) :
    exc (Z ⊓ G) (Q ⊔ (A ⊔ B)) ≤ exc Z (Q ⊔ A) * rk U + (rk N - rk Q) * (|1 - rk B - rk U - rk V| + rk (U ⊓ B) + rk (V ⊓ (B ⊔ G))) := by
  let φ (X : L.Sub Unit) := (Z ⊔ Q) ⊓ (Q ⊔ X)
  have flat {X} (x : Flat X) (_ : On Sᶜ X) : rk (φ X) = rk Q + exc Z Q * rk X := by
    have := x.excess_pow_sup (X := Z ⊔ Q) (Y := Q) (by sites) (by sites)
    rw [pow_unit, sup_comm X, excess_eq_rank_sub_rank_inf₂, excess_of_ge₂ le_sup_right] at this
    simp only [exc]; linarith
  have sum {X Y} (_ : On Sᶜ X) (_ : On Sᶜ Y) : rk (φ X) + rk (φ Y) ≤ rk (φ X ⊔ φ Y) + rk Q + (rk N - rk Q) * rk (X ⊓ Y) := by
    have e := q.sup_inf (X := X) (Y := Y) (by sites) (by sites)
    have := q.excess_pow_sup_le_of_flat (X := X ⊓ Y) (Y := ⊥) (Z := φ X ⊓ φ Y) n l oq on (by sites) (by sites) (by rw [pow_unit]; exact inf_le_of_left_le (inf_le_of_left_le (sup_le z l)))
    rw [e, pow_unit, excess_eq_zero₂.2 (inf_le_inf inf_le_right inf_le_right), sup_bot_eq] at this
    simp only [exc, sup_bot_eq, rk_bot] at this
    linarith [rk_sup_add_inf (φ X) (φ Y), rk_mono (le_sup_left (a := φ X ⊓ φ Y) (b := Q))]
  have first : exc (φ U ⊔ φ B) (Q ⊔ (A ⊔ B)) ≤ exc Z (Q ⊔ A) * rk U := by
    have e := u.excess_inf_pow (X := Z ⊔ Q) (Y := Q ⊔ A) (by sites) (by sites)
    rw [pow_unit, show exc (Z ⊔ Q) (Q ⊔ A) = exc Z (Q ⊔ A) by simp [exc, sup_assoc]] at e
    grw [excess_sup_le₂, excess_eq_zero₂.2 (show φ B ≤ _ from inf_le_of_right_le (sup_le_sup_left le_sup_right _)), ← e,
      show φ U = Q ⊔ (Z ⊔ Q) ⊓ U by rw [inf_comm, ← sup_inf_assoc_of_le _ le_sup_right, inf_comm], excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, zero_add, add_zero]
    exact excess_mono₃ le_rfl (sup_le_sup_left le_sup_left _)
  have mono : Monotone φ := fun _ _ h => inf_le_inf_left _ (sup_le_sup_left h _)
  have small : exc Z Q * (1 - rk B - rk U - rk V) ≤ (rk N - rk Q) * |1 - rk B - rk U - rk V| := by
    have := exc_nonneg Z Q
    grw [← excess_of_ge₂ l, ← z, ← le_abs_self]
  grw [show Z ⊓ G ≤ φ (B ⊔ G) from inf_le_inf le_sup_left (le_sup_of_le_right le_sup_right), excess_triangle₄ _ (φ U ⊔ φ B), first,
    excess_of_ge₂ (sup_le (mono (le_sup_of_le_right le)) (mono le_sup_left))]
  linarith [sum ou ob, sum ov (Class.sup _ ob og), flat b ob, flat u ou, flat v ov, rk_mono (show φ V ⊔ φ (B ⊔ G) ≤ _ from sup_le inf_le_left inf_le_left),
    show exc Z Q = rk (Z ⊔ Q) - rk Q from rfl]

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {Y : Presented k S}

def Presented.Meaning.Multiplies (M : Y.Meaning f) : Prop := ∀ ⦃J G : k.Sub Unit⦄ ⦃A B δ R⦄, M.Takes J A δ → Set.Countable R → Y.sites ⊆ R → On R J → On R A →
  On Rᶜ G → On Rᶜ B → M.Takes (J ⊓ G) (A ⊔ B) (δ * exc (Fun.const k G) (Fun.map f (S.toFun B)))

variable [Complete k] [IsRich k] {I : Type} {l : Filter I} [l.NeBot] {L : I → Lin} [∀ i, Sited (L i)] {P : I → Type} {w : ∀ i, Weight (P i)} [∀ i, (w i).IsMean]
  {T : Set Site} {𝒮 : Stages S f l L w} {τ : Target L P T}

theorem Stages.Presents.multiplies (p : 𝒮.Presents τ Y) (gen : 𝒮.Generic) : p.meaning.Multiplies := by
  rintro J G A B δ R ⟨le, off, Z, z, n, s⟩ c sub oj oa og ob
  refine ⟨inf_le_of_left_le le, ?_⟩
  rw [p.sites] at sub
  have o : old (Fun.const k).range (Fun.map f (S.toFun B)) :=
    S.rich.compatible_with_map (((Fun.map f).comp S.toFun).toPartialFieldEmb ⊤) le_top (fun _ _ X x => ⟨f (S.const.toLin X), trivial, by simp [S.toFun_const x]⟩) trivial
      (le_baseConstants_of_swaps S.swaps trivial)
  obtain ⟨U, lu, ou, ru, eu⟩ := exists_section f c og ob
  obtain ⟨_, ⟨V, -, rfl⟩, -, ov, rv, ev⟩ := Frames.exists_section (Fun.const k).rich_range (Class.top _) (Class.sup _ o (le_baseConstantPart ((Fun.const k).range_self G))) c
    (Class.top _) (Class.sup _ ((Fun.map f).on (S.toFun.on ob)) ((Fun.const k).on og)) (exc_nonneg ..) le_rfl
  replace ov := (Fun.const k).on_iff.1 ov
  rw [Emb.rk_eq] at rv
  obtain ⟨⟨T₁, l₁, c₁, og⟩, ⟨T₂, l₂, c₂, ob⟩, ⟨T₃, l₃, c₃, ou⟩, T₄, l₄, c₄, ov⟩ :=
    And.intro (On.exists_countable og) (And.intro (On.exists_countable ob) (And.intro (On.exists_countable ou) (On.exists_countable ov)))
  have c' := (c₁.union c₂).union (c₃.union c₄)
  obtain ⟨j, R₁, r, c₁, d₁, o₁⟩ := 𝒮.const.exists_off (X := J) c' (by sites)
  obtain ⟨a, R₂, va, c₂, d₂, o₂⟩ := 𝒮.value.exists_off (X := A) (τ.countable.union c') (by sites)
  replace c' := τ.countable.union (c₁.union c₂)
  obtain ⟨b, R₃, vb, qb, c₃, d₃, o₃⟩ := 𝒮.value.exists_flat_off (X := B) c' (by sites)
  obtain ⟨u, R₄, vu, qu, c₄, d₄, o₄⟩ := 𝒮.const.exists_flat_off (X := U) c' (by sites)
  obtain ⟨v, R₅, vv, qv, c₅, d₅, o₅⟩ := 𝒮.const.exists_flat_off (X := V) c' (by sites)
  obtain ⟨g, R₆, vg, c₆, d₆, o₆⟩ := 𝒮.const.exists_off (X := G) c' (by sites)
  replace vg := sup_of_le_left lu ▸ 𝒮.const.sup vg vu
  choose π Q e _ _ d₇ o₇ using fun i => exists_perm_fresh c' ((c₃.union c₄).union (c₅.union c₆)) (Z i)
  have e' i s (m : s ∈ T) := e i s (.inl m)
  replace n i : perm (π i) (Z i) ≤ τ.N i := by simpa [On.fixed (τ.on i) (e' i)] using (perm (π i)).mono (n i)
  have lim {X : k.Sub Unit} {x} (r : 𝒮.const.Rep X x) := (𝒮.const.rk r).comp (tendsto_fst_inMean (w := w))
  have t : Tendsto (fun x => |1 - rk (b x) - rk (u x.1) - rk (v x.1)| + rk (u x.1 ⊓ b x) + rk (v x.1 ⊓ (b x ⊔ (g x.1 ⊔ u x.1)))) (inMean l w) (𝓝 0) := by
    convert (((((𝒮.value.rk vb).const_sub 1).sub (lim vu)).sub (lim vv)).abs.add ((lim vu).sub (gen vu vb))).add
      ((lim vv).sub ((gen (𝒮.const.sup vv vg) vb).sub (gen vg vb))) using 2 with x
    · rw [Hulls.excess_sup_eq_add₅ (v _), excess_eq_rank_sub_rank_inf₂ (u _), excess_eq_rank_sub_rank_inf₂ (v _)]; simp
    · rw [Hom.map_sup, Hulls.excess_sup_eq_add₅, ev, eu, rv, Hulls.exc_sup_eq_sub_of_le le_top, ← ru, excess_of_ge₂ le_top]; simp
  have bdd : Bdd fun x : Σ i, P i => |1 - rk (b x) - rk (u x.1) - rk (v x.1)| + rk (u x.1 ⊓ b x) + rk (v x.1 ⊓ (b x ⊔ (g x.1 ⊔ u x.1))) :=
    have h := bdd_rk (L := fun x : Σ i, P i => L x.1) (ι := Unit)
    (((((Bdd.const 1).sub (h _)).sub (h _)).sub (h _)).abs.add (h _)).add (h _)
  refine .intro (Z := fun i => perm (π i) (Z i) ⊓ (g i ⊔ u i)) (by sites) (𝒮.const.inf (𝒮.const.congr r ?_) vg) (fun i => by simpa using inf_le_of_left_le (n i))
    (𝒮.value.sup va vb) (fun x => by sites [o₂ x, o₃ x])
    ((((s a va fun x => by sites [o₂ x]).mul (𝒮.const.rk vu) fun _ => rk_nonneg _).add (tendsto_mean t bdd).atMost).mono (fun i => ?_) (by simp [ru]))
  · refine (dist_self J ▸ 𝒮.const.dist r z).congr fun i => ?_
    rw [← (perm (π i)).dist_eq, On.fixed (On.inr (On.inl (o₁ i))) (e i)]
  rw [← τ.share_perm (e' i) a]
  simp only [fun x => On.fixed (On.inr (On.inr (o₂ x))) (e i)]
  have mean {x y c : P i → ℝ} {t} (_ : Bdd x) (_ : Bdd y) (_ : Bdd c) (h : ∀ z, x z ≤ y z * t + τ.r i * c z) : w i x / τ.r i ≤ w i y / τ.r i * t + w i c := by
    simpa [add_div, (τ.pos i).ne', div_mul_eq_mul_div] using div_le_div_of_nonneg_right ((w i).mono h) (τ.pos i).le
  refine mean (Bdd.exc (L := L i) _ _) (Bdd.exc (L := L i) _ _) (bdd.comp (Sigma.mk i)) fun z => ?_
  have := o₂ ⟨i, z⟩; have := o₃ ⟨i, z⟩; have := o₄ i; have := o₅ i; have := o₆ i; have := o₇ i; have := d₇ i; have := τ.on i; have := τ.on_ker i z
  grw [pow_unit, (τ.flat_ker i z).excess_mul_le₂ (S := (R₃ ∪ R₄ ∪ (R₅ ∪ R₆))ᶜ) (τ.flat i) (qb ⟨i, z⟩) (qu i) (qv i) (τ.le i z) (n i) le_sup_right, τ.rank]
  all_goals first | (have := rk_nonneg (u i ⊓ b ⟨i, z⟩); have := rk_nonneg (v i ⊓ (b ⟨i, z⟩ ⊔ (g i ⊔ u i))); positivity) | sites

end RankTwoForms.Descent
