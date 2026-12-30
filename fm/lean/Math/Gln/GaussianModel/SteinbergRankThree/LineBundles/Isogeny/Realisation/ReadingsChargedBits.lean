import Gln.GaussianModel.Foundations.Motives.Readings.Main
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.BinaryDigitsBits
import Gln.GaussianModel.Foundations.Theta.Marks.Bits
noncomputable section
namespace SteinbergRankThree.Isogeny.World
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Split Equiv

theorem hasCharges (L : Lin) [World L] [h : HasReadings L] : Theta.Marks.HasCharges L (∫ x, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1) := fun β _ site inj => by
  obtain ⟨R, rfl⟩ : ∃ R : SitedCharts L 2 β, R.site = site := by
    have := Fact.mk (one_lt_two (α := ℕ))
    let R := Split.restrict (h.sited 2 (β ⊕ ℕ)).choose .inl
    obtain ⟨g, e⟩ := Equiv.Perm.exists_extending_pair _ _ R.site.injective inj
    exact ⟨transport R (perm g) ⟨site, inj⟩ (fun o => by simpa only [Set.image_image, e] using! On.image o g) ((Integers.constants L).perm_mem g), rfl⟩
  let b := finTwoEquiv
  let c : Perm (β → Bool) →* Gate β (Fin 2) :=
    (Equiv.piCongrRight fun _ => b.symm).permCongrHom.toMonoidHom.codRestrict _ fun γ => ⟨.univ, Set.finite_univ, by simp, by simp⟩
  have ap γ x s : (c γ).1 x s = b.symm (γ (b ∘ x) s) := rfl
  have lies {I γ} (h : IsGate I γ) : GateOn I (c γ).1 :=
    ⟨fun x s m => by simp [ap, h.writes _ s m], fun e s m => congrArg b.symm (h.reads _ _ (fun _ m => congrArg b (e m)) s m)⟩
  let f := (Finsupp.equivFunOnFinite (α := β) (M := ℝ)).symm
  have dot ξ η : (R.q (f ξ)).pair (R.q (f η)) = ∑ b, ξ b * η b := by simp [R.pair_q, Finsupp.sum_fintype, f]
  exact ⟨{
    gate γ := Aut.emb (R.gate (c γ))
    gate_one := by simp
    gate_mul := by simp [Aut.emb_mul]
    isBundle_gate _ _ := (Aut.bundle_embedding_iff _).2
    height_gate _ _ := Aut.ht_emb _
    gate_fix h o := Aut.emb_eq_self ⟨_, R.on_gate (lies h), o⟩
    on_gate h l := Aut.mem_emb (On.mono (R.on_gate (lies h)) l)
    q ξ := R.q (f ξ)
    on_q ξ t := On.mono (R.on_q _ t) (Set.image_mono fun _ => Finsupp.mem_support_iff.1)
    isBundle_family _ t := (R.neutral_q _ t).1
    ht_q _ t := (R.neutral_q _ t).2
    mean_q _ := (moments_of_law (R.law_q _)).1
    pair_q := dot
    integrable_q _ := (hasKurtosisBound_of_law (R.law_q _)).1
    fourth_q ξ := (hasKurtosisBound_of_law (R.law_q _)).2.trans_eq (by rw [← Flag.pair_self, dot]; simp only [sq])
    gate_q t h k := (Aut.emb_unit ..).trans congr($(R.gate_q (relates_self (c := f _) (lies h) k)) t)
    move_q {γ} σ ξ t h := (Aut.emb_unit ..).trans congr($(R.gate_q (γ := c γ) (c := f ξ) (c' := f (ξ ∘ σ)) fun τ x y =>
      σ.symm.forall_congr (by simp [ap, h, f])) t) }⟩

end SteinbergRankThree.Isogeny.World
