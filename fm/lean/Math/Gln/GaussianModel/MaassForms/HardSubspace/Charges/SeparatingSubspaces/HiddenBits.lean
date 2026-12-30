import Gln.GaussianModel.MaassForms.HardSubspace.Charges.Cube
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.DigitPlacements
import Gln.GaussianModel.Foundations.Cube.InfinitelyManySites.FiniteStage

noncomputable section
namespace Maass.HardSubspace₂.Charges
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Split Filter Topology Equiv MeasureTheory Lin.Map
open GaussianFoundations.TestsBoundedBy (move even odd)
open GaussianFoundations.Cube.InfiniteSiteLimit (restrictGate resPerm restrictGate_apply resPerm_apply res_surjective isGate_restrictGate)
variable {L K : Lin} [World L]

theorem indep_move {ι κ : Type} [Finite ι] [Finite κ] (X : L.Sub ι) (Y : L.Sub κ) : Indep (move odd X) (move even Y) :=
  On.indep (on_move _ _) (on_move _ _) (Set.disjoint_range_iff.2 (by simp))

theorem image_le_of_indep {f : End L} {X : L.Sub Unit} (h : Indep f.graph X) : f.image X ≤ X := image_le_iff.2 fun x m => by
  obtain ⟨v, ⟨g, q⟩, rfl⟩ := (map_inf_pow h .fst).ge (show x ∈ _ by simpa)
  simpa [mem_graph.1 g] using Lin.Sub.mem_pow.1 q (.inr ())

structure LooseBits (K : Lin) [Ranked K] [Degrees K] where
  gate : Perm (Site → Bool) → End K
  gate_one : gate 1 = 1
  gate_mul {I : Finset Site} {γ δ} : IsGate ↑I γ → IsGate ↑I δ → gate (γ * δ) = gate γ * gate δ
  size_gate_zero (γ) : Size (gate γ) 0
  q : (Site →₀ ℝ) → K.SubspaceFlag
  neutral (ξ t) : Neutral (q ξ t)
  pair (ξ η) : (q ξ).pair (q η) = ξ.sum fun s x => x * η s
  integrable (s) : Integrable (fun x => x ^ 4) (q (.single s 1)).law
  gateApplyMem {I : Finset Site} {γ} {ξ : Site →₀ ℝ} (t) : IsGate ↑I γ → (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) → ∀ x ∈ q ξ t, gate γ x ∈ q ξ t
  move_q {I : Finset Site} {σ : Perm Site} {γ : Perm (Site → Bool)} {ξ η : Site →₀ ℝ} (t) : (∀ s ∉ I, σ s = s) → (∀ x, γ x = x ∘ σ) →
    (∀ s, η s = ξ (σ s)) → ∀ x ∈ q ξ t, gate γ x ∈ q η t

variable [Ranked K] [Degrees K]

structure LooseBits.Ignores (B : LooseBits K) (f : End K) : Prop where
  gate (γ) : Commute (B.gate γ) f
  q (ξ t) : ∀ x ∈ B.q ξ t, f x ∈ B.q ξ t

section
variable {𝒰 : Ultrafilter (Finset Site)} (Λ : Limit 𝒰 (fun _ => L) (fun _ => 1) K)

def OnOdd (f : End K) : Prop := ∃ a : Finset Site → End L, ToMap Λ (fun F => (move odd).onEnd Unit (a F)) f

def flagLim : Flag.Lim (K.Sub Unit) (𝒰 : Filter (Finset Site)) fun _ => L.Sub Unit := ⟨Λ.To, Λ.to_top, Λ.to_inf, Λ.tendsto_rk⟩

variable {Λ} in
theorem maps_of_tends {a f y z v w} (h : ToMap Λ a f) (hy : (flagLim Λ).Tends y v) (hz : (flagLim Λ).Tends z w)
    (e : ∀ᶠ F in 𝒰, ∀ t, (a F).image (y F t) ≤ z F t) (t) : ∀ x ∈ v t, f x ∈ w t := fun x m => by
  obtain ⟨⟨Y, y, n⟩, Z, z, n'⟩ := And.intro hy hz
  have : f.image (v t) ≤ w t := ge_of_tendsto (w.tendsto_lt t) <| eventually_nhdsWithin_of_forall fun s l =>
    (f.image_mono (n l).1).trans (((flagLim Λ).le (h.image (y s)) (z s) (e.mono fun _ e => e s)).trans (n'.le s))
  exact this (mem_image.2 ⟨x, m, rfl⟩)

variable (big : ∀ I, ∀ᶠ F : Finset Site in 𝒰, I ⊆ F) (lim : ∀ {ι : Type} [Finite ι] {X : Finset Site → L.Sub ι}, Tame 𝒰 (fun _ => 1) X → ∃ Y, Λ.To X Y)
include big lim

theorem exists_looseBits [Complete K] {C} (Q : ∀ F : Finset Site, Cube L F C) : ∃ B : LooseBits K, ∀ f, OnOdd Λ f → B.Ignores f := by
  have ex {ι : Type} [Finite ι] {X : Finset Site → L.Sub ι} (h : ∀ F, Neutral (X F)) : ∃ Y, Λ.To (fun F => move even (X F)) Y ∧ Neutral Y := by
    replace h F : Neutral (move even (X F)) := let ⟨g, e⟩ := TestsBoundedBy.exists_move_eq even (X F); e ▸ (neutral_perm g).2 (h F)
    exact (lim (.of_ht_le (C := 0) (.of_forall fun F => ⟨(h F).1, by simp [(h F).2]⟩))).imp fun _ t => ⟨t, neutral_of_to t h⟩
  have this γ : ∃ g, ToMap Λ (fun F => (move even).onEnd Unit (ofAut ((Q F).gate (restrictGate F γ)))) g ∧ Size g 0 := by
    obtain ⟨G, t, n⟩ := ex fun F => ((Q F).gate (restrictGate F γ)).2.1
    simp only [Hom.map_graph] at t
    exact (exists_toMap t).imp fun g u => ⟨u, size_zero.2 (show Neutral _ from t.unique u ▸ n)⟩
  choose gate tg size using this
  have emb := Flag.Map.isEmb_ofEmb (ι := Unit) (move (L := L) even)
  let y (ξ : Site →₀ ℝ) (F : Finset Site) := ((Q F).q (ξ ·)).map (.ofEmb (move even))
  have four s c : ∀ᶠ F in 𝒰, Integrable (· ^ 4) (y (.single s c) F).law ∧ ∫ t, t ^ 4 ∂(y (.single s c) F).law ≤ C * c ^ 4 :=
    (big {s}).mono fun F m => by
      have : (fun x : F => Finsupp.single s c x) = Pi.single ⟨s, by simpa using m⟩ c := by
        ext x; simp [Finsupp.single_apply, Pi.single_apply, Subtype.ext_iff, eq_comm]
      simpa only [y, emb.law, this] using (Q F).fourth _ c
  have U ξ : Flag.UnifSq 𝒰 (y ξ) := by
    induction ξ using Finsupp.induction_linear with
    | zero => simpa using Flag.UnifSq.of_fourth (four (Classical.arbitrary _) 0)
    | add ξ η a b => convert a.add b; exact (congrArg (GaussianFoundations.Flag.map · _) ((Q _).add (ξ ·) (η ·))).trans (emb.map_add ..)
    | single s c => exact .of_fourth (four s c)
  have this ξ : ∃ w, (flagLim Λ).Tends (y ξ) w ∧ w.In (Neutral ·) := by
    choose Y h k using fun t => ex fun F => (Q F).neutral (ξ ·) t
    have n := Flag.near_reg (Flag.Lim.tame (Λ := flagLim Λ) (y := y ξ) (Y := Y) h (U ξ))
    exact ⟨_, ⟨Y, h, n⟩, n.isIn (closed_neutral _) k⟩
  choose q tq neutral using this
  have maps {γ} {ξ η : Site →₀ ℝ} (e : ∀ᶠ F in 𝒰, (Q F).gate (restrictGate F γ) • (Q F).q (ξ ·) = (Q F).q (η ·)) :=
    maps_of_tends (tg γ) (tq ξ) (tq η) (e.mono fun F e t => ((Hom.map_image _).symm.trans congr(move even ($e t))).le)
  refine ⟨{
    gate, size_gate_zero := size, q, neutral
    gate_one := (tg 1).eq .one (.of_forall fun F => ?_)
    gate_mul {I γ δ} h h' := (tg _).eq ((tg γ).comp (tg δ)) ((big I).mono fun F l => ?_)
    pair ξ η := tendsto_nhds_unique_of_eventuallyEq ((tq ξ).pair (tq η) (U ξ) (U η)) tendsto_const_nhds
      ((big ξ.support).mono fun F l => (emb.pair ..).trans (((Q F).pair ..).trans ?_))
    integrable s := ((tq _).integral_le (U _) (by fun_prop) (B := 0) (fun _ => by positivity) tendsto_const_nhds (four s 1)).1
    gateApplyMem {I _ _} t h e := maps ((big I).mono fun F l => (Q F).gateSmulEq (isGate_restrictGate h l) fun a m b => e a m b) t
    move_q {I σ γ ξ η} t h e e' := maps ((big I).mono fun F l => ?_) t }, fun f ⟨a, t⟩ =>
    ⟨fun γ => ((tg γ).comp t).eq (t.comp (tg γ)) (.of_forall fun F => (commute_of_indep ?_).symm),
      fun ξ => maps_of_tends t (tq ξ) (tq ξ) (.of_forall fun F t => image_le_of_indep ?_)⟩⟩
  · have : restrictGate F 1 = 1 := Equiv.ext ((res_surjective _).forall.2 (restrictGate_apply (I := ∅) ⟨by simp, by simp⟩ (by simp)))
    simp only [this, map_one]
  · have g : IsGate ↑I (γ * δ) := ⟨fun x b m => (h.writes _ b m).trans (h'.writes x b m), fun x y e => h.reads _ _ (h'.reads x y e)⟩
    have : restrictGate F (γ * δ) = restrictGate F γ * restrictGate F δ :=
      Equiv.ext ((res_surjective _).forall.2 (by simp [restrictGate_apply g l, restrictGate_apply h l, restrictGate_apply h' l]))
    simp only [this, map_mul]; rfl
  · rw [ξ.sum_of_support_subset l _ (by simp), ← Finset.sum_coe_sort F]
  · have g : IsGate ↑I γ := ⟨by simp +contextual [e, h], fun x y k b m => by simpa [e, resPerm_apply h le_rfl] using k _ (resPerm I σ ⟨b, m⟩).2⟩
    convert (Q F).move_q (g := restrictGate _ γ) (σ := resPerm _ σ) (ξ ·) ((res_surjective _).forall.2 fun x => by
      ext; simp [restrictGate_apply g l, e, resPerm_apply h l])
    simp [e', resPerm_apply h l]
  all_goals simp only [Hom.onEnd_apply, ← Hom.map_graph]; exact indep_move _ _

theorem exists_hidden_odd : ∃ H : Hidden L K, (∀ {a f}, H.To a f → OnOdd Λ f) ∧ ∀ σ, OnOdd Λ (H.θ σ) := by
  choose d θ size rank sθ one mul conj using exists_induced L
  choose v term using fun D : L.Div => Λ.exists_div (fun _ => D) (.of_forall fun _ => le_rfl)
  let div : L.Div →ₗ[ℝ] K.Div := ⟨⟨v, fun _ _ => Λ.div_ext (by simp [term])⟩, fun _ _ => Λ.div_ext (by simp [term])⟩
  have ex {a : Finset Site → End L} {D} (h : ∀ F, Size (a F) D) : ∃ f, ToMap Λ a f ∧ Size f (div D) := by
    simp only [size_iff, deg, sub_nonneg] at h ⊢
    obtain ⟨G, t⟩ := lim (X := fun F => (a F).graph) (.of_ht_le (C := ddeg |D|) (.of_forall fun F => ⟨(h F).1, by
      simpa [vol_zero] using (h F).2.trans (le_of_abs_le (by
        simpa [vol_zero] using abs_vol_sub_vol_le_sum (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => D) (a F).graph))⟩))
    obtain ⟨f, t⟩ := exists_toMap t
    refine ⟨f, t, Limit.To.ht_le_of_tendsto t (.of_forall fun F => ?_) (Λ.tendsto_vol _ t)⟩
    rw [div_one, div_one]; convert h F with (_ | _) <;> simp [div, term]
  let μ := (move (L := L) odd).onEnd Unit
  choose Θ t s using fun σ => ex fun F => size_move odd (sθ F σ)
  have ev {P : Placement → Prop} (h : ∀ᶠ p in apart, P p) : ∀ᶠ F : Finset Site in 𝒰, ∀ p, Set.InjOn p F → P p :=
    let ⟨F, h⟩ := eventually_apart.1 h; (big F).mono fun _ l p i => h p (i.mono l)
  exact ⟨{
    To a := ToMap Λ fun F => μ (d F a)
    one := by simpa [← Pi.one_def] using ToMap.one
    mul h k := by convert h.comp k; exact map_mul (μ.comp (d _)) _ _
    sub h k := by convert h.sub k; exact map_sub (μ.comp (d _)) _ _
    eq {a b _ _} h k e := h.eq k ((ev e).mono fun F e => congrArg μ (graph_injective (dist_le_zero.1 (by
      rw [dist_graph, ← map_sub]; linarith [rank F (a - b) 0 fun p i => by simp [e p i]]))))
    div
    div_inf D E := show v (D ⊓ E) = v D ⊓ v E from Λ.div_ext fun n => by rw [Λ.term_inf, term, term, term]
    divisorDegree_div D := tendsto_nhds_unique (Λ.tendsto_divisorDegree (div D)) (by simp [div, term])
    exists_to h := ex fun F => size_move odd (size F _ _ h)
    rank h e := le_of_tendsto (h.image Λ.to_top).tendsto_rk ((ev e).mono fun F e => by
      simpa only [μ, Hom.onEnd_apply, Hom.map_image, Lax.map_top] using ((move odd).rk_eq _).trans_le (rank F _ _ e))
    θ := Θ
    size_θ σ := map_zero div ▸ s σ
    θ_one := (t 1).eq .one (.of_forall fun F => by rw [one, map_one])
    θ_mul τ F h := (t _).eq ((t _).comp (t τ)) ((big F).mono fun _ l => by rw [mul _ _ _ fun s m => h s (mt (@l s) m), map_mul]; rfl)
    conj h k := ((t _).comp h).eq (k.comp (t _)) (.of_forall fun F => SemiconjBy.map (conj F _ _) μ) }, fun t => ⟨_, t⟩, fun σ => ⟨_, t σ⟩⟩

end

theorem exists_hidden_bits {C} (Q : ∀ F : Finset Site, Cube L F C) : ∃ (K : Lin) (_ : Ranked K) (_ : Complete K) (_ : Degrees K)
    (H : Hidden L K) (B : LooseBits K), (∀ {a f}, H.To a f → B.Ignores f) ∧ ∀ σ, B.Ignores (H.θ σ) := by
  have : Unbounded (atTop : Filter (Finset Site)) := ⟨_, tendsto_card_atTop_atTop⟩
  have big (I : Finset Site) := Ultrafilter.of_le _ (eventually_ge_atTop I)
  obtain ⟨K, _, _, Λ, lim, c⟩ := Limit.exists (.of (atTop : Filter (Finset Site))) (fun _ => L) fun _ => one_pos
  replace c := c inferInstance
  obtain ⟨B, h⟩ := exists_looseBits Λ big lim Q
  obtain ⟨H, a, b⟩ := exists_hidden_odd Λ big lim
  exact ⟨K, ‹_›, c, ‹_›, H, B, fun t => h _ (a t), fun σ => h _ (b σ)⟩

end Maass.HardSubspace₂.Charges
