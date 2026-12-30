import Gln.GaussianModel.FormsAsCovers.Period.FarTests

namespace FormsAsCovers.Period.Base

open GaussianFoundations FormsAsCovers.Tests Filter Space Tests.Sheaves
open GaussianFoundations.Ideles (Place)

variable {F P P' ι : Type} [Field F] [NumberField F] {Z : Flow} {B : Boxes F Z ι} {Y : Space P} {i : P' → P} {𝒯 : AddSubmonoid (Z → ℝ)} {A : Set ι} {r : ℝ}
  (D : Base B Y 𝒯) {U V W : P → ℝ}

theorem slight_box (𝔭) (u : U ∈ Y.Div ∧ 0 ≤ U) (v : V ∈ Y.Div ∧ 0 ≤ V) (w : W ∈ Y.Div ∧ 0 ≤ W) (f : Y.FlatOn {p | 0 < D.special 𝔭 p} V)
    (x : Below (U ⊓ V) (D.special 𝔭)) (y : Below (U ⊓ W) (D.special 𝔭)) : ∀ᶠ T in Y.rich, ∀ ⦃T' ρ χ χ₀ a δ⦄, D.Localises i T T' ρ χ χ₀ →
      T'.IsTest (T'.LiesOn (D.special 𝔭 ∘ i)) a δ → T'.Slight (D.special 𝔭 ∘ i) (W ∘ i) (U ∘ i) δ → ∀ M, δ (ρ (T.cone V (T.cone U M))) = 0 := by
  filter_upwards [eventually_flatAt (D.special_div 𝔭) v.1 v.2 f, liesOn_box u.1 u.2 v.1 (.self v.1 v.2), liesOn_box u.1 u.2 w.1 (.self w.1 w.2),
    eventually_div u.1] with T f v w d T' ρ χ χ₀ a δ l t s M
  obtain ⟨⟨c, _, s⟩, ⟨b, _, mass⟩, _, t⟩ := And.intro (s 2) (And.intro (l.mass 𝔭) (l.comp t))
  refine eq_zero_of_bounded (b := c * (b * ((T.cost 1 + 1) * T.mass (T.cone W (T.cone U M))))) fun n => ?_
  obtain ⟨on, e, -⟩ := f.multiples t ((v.2 M).of_isBelow x) n
  have k := T.cone_comm ⟨d, u.2⟩ (f.nsmul n).1 M ▸ T.kills_cone ⟨d, u.2⟩ (T.cone (n • V) M)
  dsimp only [Function.comp_apply] at e
  grw [← e, s _ ((l.restricts 𝔭).liesOn on on) (l.kills 𝔭 on k), ← l.cone 𝔭 w.1 on, mass _ ((thick_liesOn _).cone w.1 on), T.cone_comm w.1 (f.nsmul n).1,
    (f.nsmul n).mass_cone ((w.2 M).of_isBelow y)]

theorem box_eq_zero_of_slight (h : IsDenseProfileMonoid 𝒯) (J) {ψ} (m : ψ ∈ 𝒯) : ∀ᶠ T in Y.rich, ∀ ⦃T' ρ χ χ₀ a b δ M⦄, D.Localises i T T' ρ χ χ₀ → HasSummands T b → D.IsThick T M J →
    T'.IsTest (T'.LiesOn (D.special (B.prime J) ∘ i)) a δ → T'.Slight (D.special (B.prime J) ∘ i) (D.z' (B.prime J) ∘ i) (D.fibre J ∘ i) δ →
      δ (ρ (D.box T M J ψ)) = 0 := by
  obtain ⟨V, near⟩ := D.exists_near h (B.prime J) m
  have slight {θ V} (v : D.Cuts (B.prime J) θ V) := D.slight_box (i := i) (B.prime J) ⟨D.fibre_div J, D.fibre_nonneg J⟩ ⟨v.div, v.nonneg⟩
    ⟨(D.legs_div _).2, (D.legs_nonneg _).2⟩ v.isFlat.flat v.meet (D.below_inf J (D.legs_nonneg (B.prime J)).2)
  filter_upwards [D.tendsto_box m near, eventually_swap (near.mono fun _ k => slight k.choose_spec.1)] with T lim zero T' ρ χ χ₀ a b δ M l sum thick t s
  exact tendsto_nhds_unique_of_eventuallyEq (lim sum (l.comp t).choose_spec thick) tendsto_const_nhds (zero.mono fun _ z => z l t s M)

variable (i r) in
def Decomposes (T' : Tests.Sheaves P') (𝔭 : Place F) (I : Finset ℕ) (t : ℕ → T'.Ob → ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ (δ : T'.Ob → ℝ) (δ' : ℕ → T'.Ob → ℝ), (∃ a, T'.IsTest (T'.LiesOn (D.special 𝔭 ∘ i)) a δ) ∧
    T'.Slight (D.special 𝔭 ∘ i) (D.z' 𝔭 ∘ i) (D.z 𝔭 ∘ i) δ ∧
    (∀ j ∈ I, (∃ a, T'.IsTest (T'.LiesOn (D.special 𝔭 ∘ i)) a (δ' j)) ∧
      ∀ φ ∈ 𝒯, Window r (s j) φ → T'.Slight (D.special 𝔭 ∘ i) (D.z 𝔭 ∘ i) (D.band φ ∘ i) (δ' j)) ∧
    ∀ M, T'.LiesOn (D.special 𝔭 ∘ i) M → |∑ j ∈ I, t j M - (δ M + ∑ j ∈ I, δ' j M)| ≤ ε * T'.mass M

theorem relates (h : IsDenseProfileMonoid 𝒯) [Countable 𝒯] (count : A.Countable) : ∀ᶠ T in Y.rich, ∀ ⦃T' ρ χ χ₀ b 𝔭 I ℓ⦄ ⦃c : ℕ → ℝ⦄ ⦃t : Place F → ℝ → T'.Ob → ℝ⦄,
    D.Localises i T T' ρ χ χ₀ → HasSummands T b → (∀ s, ∃ a, T'.IsTest (T'.LiesOn (D.special 𝔭 ∘ i)) a (t 𝔭 s)) →
      (∀ s, D.Decomposes i r T' 𝔭 I (fun j => c j • t 𝔭 (s + j * ℓ)) fun j => s + j * ℓ) →
        ∀ M, (∀ J ∈ A, D.IsThick T M J) → B.Relates A 𝒯 r (fun s J ψ => t (B.prime J) s (ρ (D.box T M J ψ))) 𝔭 I c ℓ := by
  have := count.to_subtype
  have u (J) := And.intro (D.fibre_div J) (D.fibre_nonneg J)
  have v (ψ : 𝒯) := And.intro (D.band_mem_div ψ.2) (D.band_nonneg h ψ.2)
  have x (J : A) (ψ : 𝒯) := D.box_eq_zero_of_slight (i := i) h J ψ.2
  have y (J : A) (ψ : 𝒯) := D.slight_box (i := i) (B.prime J) (v ψ) (u J) ⟨(D.legs_div _).1, (D.legs_nonneg _).1⟩ (D.flat_fibre _ J)
    (inf_comm _ (D.band ψ) ▸ D.meet h J ψ.2) (inf_comm _ (D.band ψ) ▸ D.legs_meet h (B.prime J) ψ.2)
  have d (J : A) (ψ : 𝒯) := (D.dominates J).eventually.and ((eventually_nef (D.dominates J).convex).and (eventually_div (v ψ).1))
  have box (J : A) (ψ : 𝒯) := liesOn_box (u J).1 (u J).2 (v ψ).1 (.self (v ψ).1 (v ψ).2)
  simp only [← eventually_countable_forall] at x y d box
  filter_upwards [x, y, d, box, D.isLipschitz h count] with T x y d box lip T' ρ χ χ₀ b 𝔭 I ℓ c t l sum test dec M thick s ψ m ε pos
  obtain rfl | ⟨J, j⟩ := A.eq_empty_or_nonempty
  · simp [Boxes.IsLipschitz]
  obtain ⟨R, one, big⟩ := T.exists_dom (T.mem_div (d ⟨J, j⟩ 0).2.1)
  obtain ⟨R', one', big'⟩ := T.exists_dom (d ⟨J, j⟩ ⟨ψ, m⟩).2.2
  obtain ⟨C, _, mass⟩ := l.mass 𝔭
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt pos (C * (T.price R' * (T.price R * T.mass M)))
  obtain ⟨δ, δ', ⟨_, a⟩, leg, band, near⟩ := dec s η p
  refine ⟨fun j J φ => (c j • t 𝔭 (s + j * ℓ) + (-1 : ℝ) • δ' j) (ρ (D.box T M J φ)), fun j k =>
    lip sum (l.comp (((test _).choose_spec.smul (c j)).add ((band j k).1.choose_spec.smul (-1)))).choose_spec M thick, ?_⟩
  rintro J j rfl
  have dom := (d ⟨J, j⟩ 0).1 R big.2
  refine ⟨?_, fun n k φ f w => ?_⟩
  · have on : T.LiesOn (D.special (B.prime J)) (D.box T M J ψ) := ((box ⟨J, j⟩ ⟨ψ, m⟩).2 M).of_isBelow (D.meet h J m)
    have k := near _ ((l.restricts _).liesOn on on)
    have := T.price_degreeNormBound_pos one'
    obtain ⟨e, o, le⟩ := D.fibre_le J
    grw [x ⟨J, j⟩ ⟨ψ, m⟩ l sum (thick J j) a (leg.of_le e o fun _ _ => le_of_abs_le (le _)), mass _ on, mass_cone_le ⟨big'.div, D.band_nonneg h m⟩ one' big',
      mass_cone_le ⟨dom.div, D.fibre_nonneg J⟩ one dom, mul_comm η, small] at k
    simpa [Finset.sum_add_distrib, sub_eq_add_neg] using k.le
  have := y ⟨J, j⟩ ⟨φ, f⟩ l (band n k).1.choose_spec ((band n k).2 φ f w) M
  rw [T.cone_comm ⟨dom.div, D.fibre_nonneg J⟩ (box ⟨J, j⟩ ⟨φ, f⟩).1] at this
  simpa using this

end FormsAsCovers.Period.Base
