import Gln.GaussianModel.SteinbergForms.Sheets.Lines.SheetOfGenerators
import Gln.GaussianModel.SteinbergForms.Sheets.Lines.Frames

noncomputable section
namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter SteinbergRankThree

theorem Lines.Design.Fits.imp [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Λ : Type} [Fintype Λ] {ε pt a Z} {M : Λ → K.Sub Unit}
    {S : Design (Fintype.card Λ) ε} {p q : Prop} : S.Fits pt a M Z p → (q → p) → S.Fits pt a M Z q
  | ⟨T, κ, c, o, h⟩, k => ⟨T, κ, c, o, fun j => let ⟨a, R, b, c, d, e⟩ := h j; ⟨a, R, b, c, d, fun h => e (h.imp_left k)⟩⟩

variable (O : Origin)

theorem exists_sheet : ∃ (X : O.L.Sub Unit) (u : GaussianFoundations.Flow.line), O.codes.Θ.field X ∧ O.codes.Θ.cover.act u X ≠ X ∧
    ∀ ε > 0, ∃ θ > 0, ∃ δ > 0, ∃ H : ℝ, ∀ [SteinbergRankThree.Datum] (S : O.Stretch), ∃ (s : Set (RankTest S.L)) (t : RankTest S.L),
      s.Countable ∧ Bdl t.2.2.2 ∧ ht t.2.2.2 ≤ H ∧ ∀ {𝒱} (𝔊 : GroundField S 𝒱) (𝒦), KeepsRanks (fun Y => 𝔊.point Y) s →
        rk (t.2.2.2.map t.2.2.1) ≤ test θ t.2.2.1 (𝔊.point t.2.2.2) + δ →
        (∃ e : PartialFieldEmb O.codes.Θ.field 𝔊.K, ∀ (ι : Type) [Finite ι] (X : O.L.Sub ι), O.codes.Θ.field X → e X = 𝔊.leg O.codes.Θ.cover X) →
          ∃ x : Sheet O.codes.Θ.cover (𝔊.leg _) (GaussianFoundations.Flow.line.real (Real.log ℓ)) 𝒦,
            x.NearConstant X ε ∧ x.NearConstant (O.codes.Θ.cover.act u X) ε ∧ x.Generated := by
  obtain ⟨X, a, G, _, A, top, nat, gen, step⟩ := Lines.exists_steps O
  choose pt hpt using fun b : X.support => nat b b.2
  obtain ⟨s, t, ne⟩ := O.codes.Θ.exists_ne
  let u := Flow.line.real (t - s)
  obtain ⟨g, moves⟩ : ∃ g, O.codes.Θ.cover.act u (A g) ≠ A g := by
    by_contra! h
    have := PartialFieldEmb.ext_adjoin ((O.codes.Θ.cover.act u).restrict gen.le) (.refl _) (fun _ => O.codes.Θ.cover.act.const u) h
      (gen.ge (SubField.adjoin_self (constants _) O.codes.Θ.A s))
    exact ne (by simpa [u] using this.symm.trans (O.codes.Θ.cover.act_theta u s))
  let B (i : Option G) := i.elim (O.codes.Θ.cover.act u (A g)) A
  replace step : ∀ i, ∃ s D, Lines.IsStep X a s D (B i) := Option.forall.2 ⟨let ⟨_, _, h⟩ := step g; ⟨_, _, h.act u⟩, step⟩
  choose _ _ step using step
  replace gen : (constants O.L).adjoin B = O.codes.Θ.field :=
    (SubField.adjoin_le.2 ⟨le_sup_left, fun i => (step i).mem⟩).antisymm (gen.ge.trans (SubField.adjoin_comp_le (A := B) some))
  refine ⟨A g, u, (step g).mem, moves, fun ε p => ?_⟩
  obtain ⟨d, H, h⟩ := (step g).exists_fits top hpt (ε := ε / 49) (by positivity)
  obtain ⟨d', H', h'⟩ := (step none).exists_fits top hpt (ε := ε / 49) (by positivity)
  have θ0 := lt_min d.depth_pos d'.depth_pos
  refine ⟨_, θ0, _, lt_min d.δ_pos d'.δ_pos, H + H', fun S => ?_⟩
  obtain ⟨⟨t, b, l, h⟩, t', b', l', h'⟩ := And.intro (h S) (h' S)
  obtain ⟨r, bdl, sum, test⟩ := Lines.exists_test t.2.2.1 t'.2.2.1 b b'
  choose e _ all using fun i (n : ℕ) => (step i).exists_fits top hpt (ε := 1 / (n + 1)) Nat.one_div_pos_of_nat
  choose _ _ _ all using fun i n => all i n S
  obtain ⟨s, c, k⟩ := (h.and h').and (eventually_countable_forall.2 fun i => eventually_countable_forall.2 (all i))
  refine ⟨s, r, c, bdl, by linarith, fun 𝔊 𝒦 keeps low emb => ?_⟩
  obtain ⟨⟨h, h'⟩, all⟩ := k ⟨_, 𝔊⟩ keeps
  have good (i) := Lines.good fun _ p => (exists_nat_one_div_lt p).elim fun n l => ⟨_, l.le, _, (all i n).imp False.elim⟩
  obtain ⟨x, eq⟩ := Lines.exists_sheet (N := O.codes.Θ.cover) 𝒦 emb gen good
  replace low := test _ θ0 low
  refine ⟨x, ?_, ?_, _, B, gen, fun i => ⟨(good i).real, eq i⟩⟩
  · have := (h.imp fun _ => low.1.trans (add_le_add (test_mono _ _ inf_le_left θ0) inf_le_left)).exists_form (𝒦 := 𝒦) (good g).real
    rw [pow_zero, O.codes.Θ.cover.act.one_apply (step _).mem] at this; simp only [← eq] at this; exact this
  · have := (h'.imp fun _ => low.2.trans (add_le_add (test_mono _ _ inf_le_right θ0) inf_le_right)).exists_form (𝒦 := 𝒦) (good none).real
    rw [pow_zero, O.codes.Θ.cover.act.one_apply (step _).mem] at this; simp only [← eq] at this; exact this

end SteinbergForms.Sheets
