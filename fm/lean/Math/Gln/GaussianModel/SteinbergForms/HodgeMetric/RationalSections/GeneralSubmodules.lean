import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HallLemma
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableValuedFamilies
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Purity.GeneratorsLengths
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Sections
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Matrices

noncomputable section

namespace SteinbergForms.Cover.Rational
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub

variable {P ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {r t ε : ℝ} {w : Weight P}

section
variable {L : Lin} [Tensor L] [Complete L] {k : SubField L}

theorem excess_inf_right_of_le₃ {X Q Z : L.Sub ι} (l : X ≤ Q) : exc X (Z ⊓ Q) = exc X Z := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm Z, ← inf_assoc, inf_eq_left.2 l]

def Turns (k : SubField L) (w : Weight P) (A : P → L.Sub ι) : Prop := ∀ {κ : Type} [Finite κ] {C : L.Sub κ} {g : Equiv.Perm Site} {S : Set Site}, k C → S.Countable →
  (∀ x ∉ S, g x = x) → ∀ ε > 0, ∃ Θ, k Θ ∧ IsPacking Θ ∧ dist (turn Θ (perm g⁻¹ C)) C + (w fun z => dist (turn Θ (perm g⁻¹ (A z))) (A z)) < ε

theorem exists_general_unit [w.IsMean] {A : P → L.Sub Unit} (rich : k.Rich) (s : S.Countable) (o : ∀ z, On S (A z)) (lo : 0 ≤ r) (hi : r ≤ 1) (e : 0 < ε)
    (h : ∀ {g : Equiv.Perm Site} {S : Set Site}, S.Countable → (∀ x ∉ S, g x = x) →
      ∃ Θ, k Θ ∧ IsPacking Θ ∧ (w fun z => dist (turn Θ (perm g⁻¹ (A z))) (A z)) < ε) :
    ∃ G, k G ∧ rk G = r ∧ (w fun z => min r (exc ⊤ (A z))) ≤ (w fun z => exc G (A z)) + 2 * ε := by
  obtain ⟨σ, dσ, fix⟩ := Hall.exists_exchange s Set.countable_empty
  obtain ⟨Θ, m, p, d⟩ := h (s.union (s.preimage σ.injective)) fix
  obtain ⟨U, c, u⟩ := GaussianFoundations.exists_on Θ
  obtain ⟨Q, G, C, g, rG, -, dQ, H, mem⟩ := exists_isHall_of_turn (T := U \ S ∪ σ ⁻¹' S) (N := ⊤) (N' := ⊤) (ε := ε) rich s
    ((c.mono Set.sdiff_subset).union (s.preimage σ.injective)) (by sites) Set.countable_empty (le_baseConstantPart m) p (On.mono u (by sites)) k.top (Class.top _) (Class.top _)
    (by simpa [← turnEmb_apply p]) lo (by simpa)
  refine ⟨G, g, rG, (w.mono (g := fun z => exc G (A z) + ε + dist (turn Θ (perm σ⁻¹ (A z))) (A z)) fun z => ?_).trans (by simp; linarith)⟩
  have := H.near (X := ⊤) (Class.top _) (mem (Y := perm σ⁻¹ (A z)) (On.mono (S := σ ⁻¹' S) (on_perm.1 (by simpa using o z)) (by sites))) (A z)
  rw [hallRank, pow_unit, inf_comm _ ⊤, excess_inf_eq_mul_rk₂ (Class.top _) (o z) (hallSub_off (Class.top _)), rG, dist_comm] at this
  generalize hallSub S ⊤ r ⊤ (A z) = F at this
  simp only [rk_top, Nat.card_unique, Nat.cast_one, top_inf_eq, pow_unit] at this
  nlinarith [min_le_left r (exc ⊤ (A z)), min_le_right r (exc ⊤ (A z)), rk_nonneg F, rk_le_one F]

theorem Turns.exists_general [w.IsMean] {A : P → L.Sub ι} (h : Turns k w A) (rich : k.Rich) (s : S.Countable) (o : ∀ z, On S (A z)) (lo : 0 ≤ r) (e : 0 < ε) :
    ∃ G, k G ∧ rk G ≤ r ∧ (w fun z => min r (exc ⊤ (A z))) ≤ (w fun z => exc G (A z)) + ε := by
  obtain hi | hi := le_or_gt (Nat.card ι : ℝ) r
  · exact ⟨⊤, k.top, by simpa, le_add_of_le_of_nonneg (w.mono fun _ => inf_le_right) e.le⟩
  have pos := lo.trans_lt hi
  have : Nonempty ι := (Nat.card_pos_iff.1 (mod_cast pos)).1
  obtain ⟨Φ, p, m, f⟩ : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ ∧ On Sᶜ Φ := by
    obtain ⟨Φ, p, m⟩ := rich.packings ι
    obtain ⟨U, c, u⟩ := GaussianFoundations.exists_on Φ
    obtain ⟨g, d⟩ := Site.exists_disjoint c s
    exact ⟨_, p.perm g, k.perm_mem g m, On.mono (On.image u g) d.subset_compl_left⟩
  obtain ⟨U, c, u⟩ := GaussianFoundations.exists_on Φ
  obtain ⟨G, g, rG, l⟩ := exists_general_unit (w := w) (A := fun z => pack Φ (A z)) (r := r / Nat.card ι) (ε := ε / Nat.card ι / 2) rich (s.union c)
    (fun z => Class.pack _ (On.inr u) (On.inl (o z))) (by positivity) (div_le_one_of_le₀ hi.le pos.le) (by positivity) fun {g _} s f => by
      obtain ⟨Θ, t, q, d⟩ := h m s f (ε / Nat.card ι / 2) (by positivity)
      refine ⟨Θ, t, q, (w.mono (g := fun z => dist (turn Θ (perm g⁻¹ Φ)) Φ + dist (turn Θ (perm g⁻¹ (A z))) (A z)) fun z => ?_).trans_lt (by simpa using d)⟩
      simp only [← turnEmb_apply q, Hom.map_pack]
      unfold pack; grw [dist_map_le, dist_inf_inf, dist_comap_le]
  have i (z) := On.indep_compl (o z) f
  have le : (unpack Φ G).left ι ≤ (packBase Φ).pow _ := fun x m => mem_pow.2 fun j => mem_pow.1 (p.packs.unpack_le G (mem_left.1 m j.2)) j.1
  have key {Z : L.Sub ι} (i : Indep Z Φ) : exc (pack (packAlong ι Φ) ((unpack Φ G).left ι)) Z = Nat.card ι * exc G (pack Φ Z) := by
    conv_lhs => rw [← p.pack_left i]
    rw [← (p.along ι).exc_unpack_unpack, (p.along ι).unpack_pack, (p.along ι).unpack_pack, inf_eq_left.2 le, excess_inf_right_of_le₃ le, ← p.packs.exc_unpack_unpack, p.packs.unpack_pack,
      excess_inf_right_of_le₃ (p.packs.unpack_le G)]
    simp
  refine ⟨_, k.toClass.pack (k.toClass.packAlong (κ := ι) m) (k.left (k.toClass.unpack m g)), ?_, ?_⟩
  · simpa [p.packs.pack_bot, rG, mul_div_cancel₀ _ pos.ne'] using (key (Z := ⊥) (by simp)).le
  · have top (z) : exc ⊤ (pack Φ (A z)) = exc ⊤ (A z) / Nat.card ι := by rw [← p.excess_pack_eq_div_card (by simp) (i z), p.packs.pack_top]
    simp only [top, min_div_div_right pos.le, Weight.div_const, div_le_iff₀ pos] at l
    simp only [key (i _), Weight.const_mul]
    exact l.trans_eq (by field_simp)

end

variable {K : Lin} [Tensor K] [ValuedField K] {k k₀ : SubField K} {X M U : K.Mod ι} {R : K.Sub ι}

@[fun_prop] theorem bdd_gens (X M : P → K.Mod ι) : Bdd fun y => gens (X y) (M y) := .of_mem fun _ => ⟨gens_nonneg .., (gens_le_rk ..).trans (rk_le_card _)⟩

theorem preact_sup_act (f : K.Map ι κ) (M Z) : f.submodulePreimage (f.act M ⊔ Z) = M ⊔ f.submodulePreimage Z := by
  refine le_antisymm (fun x m => ?_) (act_le_iff.1 (by rw [act_sup]; exact sup_le_sup_left (act_le_iff.2 le_rfl) _))
  obtain ⟨_, a, z, b, e⟩ := Lin.Sub.mem_sup.1 ((mem_preact f).1 m)
  obtain ⟨u, c, rfl⟩ := (mem_act f).1 a
  exact Lin.Sub.mem_sup.2 ⟨u, c, x - u, (mem_preact f).2 (by simpa [← e]), by simp⟩

theorem gens_act_eq (f : K.Map ι κ) (M Z) : gens (f.act M) Z = gens M (f.submodulePreimage Z) := gens_eq_of_len fun t _ => by
  rw [Filling.FilledFibreForms.len_act_eq _ _ _ ⟨t, le_sup_right⟩, ← act_twist, sup_comm, preact_sup_act, sup_comm]

theorem gens_act_le (f : K.Map ι κ) (M : K.Mod ι) {Z Z'} (l : f.act Z ≤ Z') : gens (f.act M) Z' ≤ gens M Z := (gens_act_eq ..).trans_le (gens_anti _ (act_le_iff.1 l))

theorem gens_inf_of_le (l : X ≤ U) (M) : gens X (U ⊓ M) = gens X M := by rw [← gens_inf, ← inf_assoc, inf_eq_left.2 l, gens_inf]

theorem gens_sup_sub_le (l : X ⊔ M ≲ lat R) (A Z : K.Sub ι) : gens X (M ⊔ sub A) ≤ gens X (M ⊔ sub Z) + exc (R ⊓ Z) A := by
  obtain ⟨a, b⟩ := sup_le_iff.1 (within_sub_iff.1 (l.trans_le (lat_le_sub R)))
  rw [← gens_inf_of_le a (M ⊔ sub Z), inf_comm, sup_inf_assoc_of_le _ b, inf_comm, ← Hom.map_inf]
  exact Pure.gens_sup_sub _ _ _ _ (by within)

structure Split (k k₀ : SubField K) : Prop where
  le : k₀ ≤ k
  rich : k₀.Rich
  le_old : k ≤ old k₀
  red_sup ⦃ι : Type⦄ [Finite ι] ⦃X Y : K.Sub ι⦄ : k₀ X → k₀ Y → red (X ⊔ Y) = red X ⊔ red Y

variable (K) in
theorem split_top : Split (⊤ : SubField K) Data.const := ⟨le_top, const_isRich, fun _ _ X _ => const_compatibility X, fun _ _ _ _ => red_sup_const⟩

def Split.emb (h : Split k k₀) : PartialFieldEmb k₀ K.Res := (red.toPPoint k₀).toPartialFieldEmb fun _ _ _ _ x y => by simp [← h.red_sup x y]

theorem Split.extends (h : Split k k₀) : ((red (K := K)).toPPoint ⊤).Extends h.emb := ⟨le_top, fun _ => rfl⟩

variable {Z : P → K.Sub ι}

theorem Turns.red (t : Turns k₀ w Z) (h : Split k k₀) : Turns h.emb.range w fun z => red (Z z) := fun {_ _ _ g _} mem s f ε e => by
  obtain ⟨C, c, rfl⟩ := (PartialFieldEmb.range_apply _).1 mem
  obtain ⟨Θ, m, p, d⟩ := t c s f ε e
  have l {ι : Type} [Finite ι] (X : K.Sub ι) : dist (turn (h.emb Θ) (perm g⁻¹ (Data.red X))) (Data.red X) ≤ dist (turn Θ (perm g⁻¹ X)) X := by
    rw [← Point.map_perm, show turn (h.emb Θ) (Data.red _) = Data.red (turn Θ (perm g⁻¹ X)) from turn_value h.extends m p trivial]; exact Data.red.dist_le ..
  refine ⟨h.emb Θ, (PartialFieldEmb.range_apply _).2 ⟨Θ, m, rfl⟩, ?_, (add_le_add (l C) (w.mono fun _ => l _)).trans_lt d⟩
  obtain ⟨Θ, rfl⟩ := k₀.exists_incl m
  exact (SubField.isPacking_of_emb k₀.incl p).hom h.emb.toSitedFieldEmbedding.toHom

theorem turns_const_of_isOriginal (w : Weight P) (Z : P → K.Sub ι) [w.IsMeanExchangeable Z] : Turns Data.const w Z := fun {_ _ C g _} _ s f ε e => by
  obtain ⟨l, _, off, lim⟩ := exists_const_exchanges K s f
  obtain ⟨Θ, m, d⟩ := ((off ∅ Set.countable_empty (by simp)).and
    (((lim (.dirac ()) fun _ => perm g⁻¹ C).add (lim w fun z => perm g⁻¹ (Z z))).eventually_lt_const (u := ε) (by simpa))).exists
  exact ⟨Θ, m.1, m.2.1, by simpa only [Weight.dirac_apply, perm_perm_inv] using d⟩

variable [w.IsMean]

theorem Split.exists_lat (h : Split k k₀) (b : K.Map κ ι) (t : Turns k₀ w fun z => b.preimage (Z z)) (s : S.Countable) (o : ∀ z, On S (Z z)) (lo : 0 ≤ r) (e : 0 < ε) :
    ∃ G, k₀ G ∧ rk G ≤ r ∧ (w fun z => gens (b.act (ball 0)) (b.act (lat G) ⊔ sub (Z z))) ≤ (w fun z => max (exc b.range (Z z) - r) 0) + ε := by
  obtain ⟨U, c, u⟩ := GaussianFoundations.exists_on b.graph
  obtain ⟨_, m, l, d⟩ := Turns.exists_general (Turns.red t h) (h.rich.range h.emb) (s.union c) (fun z => Data.red.on (Class.HasMap.preimage (On.inr u) (On.inl (o z)))) lo e
  obtain ⟨G, g, rfl⟩ := (PartialFieldEmb.range_apply _).1 m
  refine ⟨G, g, (red.rk_eq G).ge.trans l, (w.mono (g := fun z => max (exc b.range (Z z) - r) 0 +
    (min r (exc ⊤ (red (b.preimage (Z z)))) - exc (h.emb G) (red (b.preimage (Z z))))) fun z => ?_).trans (by rw [w.map_add, w.map_sub]; linarith)⟩
  rw [gens_act_eq, preact_sup_act, gens_ball, lead_zero, fib_sup (lat_le_ball G), preact_sub, fib_sub, fib_lat, ← Filling.FilledFibreForms.excess_preimage₄, excess_of_ge₂ le_top,
    excess_of_ge₂ le_top, exc, show h.emb G = red G from rfl, red.rk_eq, rk_top, rk_top]
  grind

theorem exists_le_rk_span_le_and_gens_le (Z' : P → K.Sub ι) [w.IsMeanExchangeable Z'] (s : S.Countable) (o : ∀ z, On S (Z' z)) (u : U ≲ lat R) (lo : 0 ≤ r)
    (e : (w fun z => max (exc R (Z' z) - r) 0 + exc (Z' z) (Z z)) < ε) : ∃ U' ≤ U, rk (span U') ≤ r ∧ (w fun z => gens U (U' ⊔ sub (Z z))) ≤ ε := by
  obtain ⟨b, rfl⟩ := Filling.FilledFibreForms.exists_act_ball (M := U) (by within)
  have : w.IsMeanExchangeable fun y => b.preimage (Z' y) := by simp only [Lin.Map.preimage, relPreimage]; infer_instance
  obtain ⟨G, -, g, l⟩ := (split_top K).exists_lat b (turns_const_of_isOriginal w _) s o lo (sub_pos.2 e)
  have le := act_mono b (lat_le_ball G)
  refine ⟨_, le, by simpa using (b.rk_image_le G).trans g, (w.mono fun z => Pure.gens_sup_sub _ _ (Z z) (Z' z)).trans ?_⟩
  have : (w fun z => max (exc b.range (Z' z) - r) 0) ≤ w fun z => max (exc R (Z' z) - r) 0 := w.mono fun z => by gcongr; simpa using u.span_le
  rw [w.map_add] at l ⊢; linarith

end SteinbergForms.Cover.Rational
