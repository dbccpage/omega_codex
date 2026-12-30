import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.IndependentPoints.IndependentExtensions
import Gln.GaussianModel.RankTwo.Arithmetic.Closure.Main

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation.Copies
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Arithmetic Strips Lin.Sub Filter Topology
open GaussianFoundations.Flow (line)

variable {L Ω : Lin} [World L] [Large L] [Tensor Ω] {Θ : Integers.Theta L} {ι : Type} [Finite ι]

theorem tendsto_rk {Θ : GaussianFoundations.Integers.Theta L} (σ τ : PartialFieldEmb Θ.field Ω) (fix : ∀ X : L.Sub ι, Neutral X → σ X = τ X) {B : L.Sub ι} (m : Θ.field B) {c : Ω.Sub ι} {r : ℝ}
    (e : ∀ u, rk (τ (Θ.cover.act u B) ⊓ c) = r) : Tendsto (fun u => rk (σ (Θ.cover.act u B) ⊓ c)) (cocompact line) (𝓝 r) := by
  obtain ⟨S, cS, oB, oc⟩ := Site.exists_large ((eventually_on B).and (eventually_on c))
  have mean {p : line → Prop} (h : ∃ᶠ u in cocompact line, p u) {ε : ℝ} (pos : 0 < ε) : ∃ (n : ℕ) (Q : Partition L (Fin n)) (u : ℕ → line),
      (∀ i, p (u i)) ∧ |∑ i, rk (Q i) * rk (σ (Θ.cover.act (u i) B) ⊓ c) - r| < ε := by
    obtain ⟨u, all, apart⟩ := Rules.exists_spread h
    obtain ⟨k, Q, Γ, h, o, const, d⟩ := exists_mix apart cS m (half_pos pos)
    have mem (i : Fin k) : Θ.field (Θ.cover.act (u i) B) := Θ.cover.act.mem _ m
    have test (τ : PartialFieldEmb Θ.field Ω) : |rk (τ Γ ⊓ c) - ∑ i, rk (Q i) * rk (τ (Θ.cover.act (u i) B) ⊓ c)| < ε / 2 := by
      have o' : (push τ.toPartialRankEmbedding Q h).In (On Sᶜ) := fun i => τ.on (h i) (o i)
      rw [← τ.dist_eq (Θ.constants_le const) (h.mix mem), τ.map_mix (Q' := push τ.toPartialRankEmbedding Q h) h (fun _ => rfl) mem] at d
      have := (abs_rk_sub_le _ _).trans_lt ((dist_inf_inf _ c _ c).trans_lt (add_lt_of_lt_of_nonpos d (dist_self c).le))
      rw [Partition.rk_mix_inf _ (fun i => o'.off_compl (τ.on (mem i) (Θ.cover.act.on _ m oB))) (o'.off_compl oc)] at this
      simpa only [push, τ.rk_eq (h _)] using this
    have l := test σ; have l' := test τ
    simp only [e, Q.mean_const] at l'
    rw [fix _ const, abs_sub_comm] at l
    exact ⟨k, Q, u, all, (abs_sub_le ..).trans_lt ((add_lt_add l l').trans_eq (by simp))⟩
  refine tendsto_order.2 ⟨fun r l => by_contra fun h => ?_, fun r l => by_contra fun h => ?_⟩ <;>
    obtain ⟨k, Q, u, all, d⟩ := mean (not_eventually.1 h) (sub_pos.2 l)
  · linarith [Q.mean_le fun i _ => not_lt.1 (all i), (abs_lt.1 d).1]
  · linarith [Q.le_mean fun i _ => not_lt.1 (all i), (abs_lt.1 d).2]

variable (C : Closure Θ)

theorem exists_point : ∃ (J : Type) (𝒲 : Ultrafilter J) (ρ : PartialFieldEmb C.old.field (FieldUltrapower 𝒲 (constants L).lin)),
    ∀ {ι : Type} [Finite ι] (c : Lin.Sub _ ι), ρ ((constants L).incl c) = udiag _ _ c := by
  obtain ⟨L', _, φ, τ, _, keeps, h⟩ := C.exists_neutral_translation
  let E := C.old.field
  let t := τ.after ((udiag _ _).comp E.incl) fun _ _ X => C.udiag_mem (C.isClosure_base.1.le (E.incl_mem X))
  have (s : Finset (Σ n, E.lin.Sub (Fin n))) : ∃ (F : SubField L') (σ : PartialFieldEmb F L),
      ∀ p ∈ s, ((into σ (constants L)).preimage t ⊓ (σ.equalizer φ.toFieldEmbedding.invOn).preimage (φ.toFieldEmbedding.comp E.incl)) p.2 := by
    have : Nonempty (Σ n, E.lin.Sub (Fin n)) := ⟨0, ⊤⟩
    obtain ⟨f, l⟩ := Set.countable_iff_exists_subset_range.1 s.countable_toSet
    obtain ⟨P, _, i, j, -, -, -, k⟩ := Large.copy φ keeps Large.swaps (fun n => E.incl (f n).2) 0 fun n => t (f n).2
    refine ⟨_, i.toFieldEmbedding.transfer j.toFieldEmbedding, fun p m => ?_⟩
    obtain ⟨n, rfl⟩ := l m
    obtain ⟨⟨Y, y⟩, ⟨Z, z, e⟩, -⟩ := k n
    refine ⟨into_apply.2 ⟨⟨Y, trivial, y⟩, ?_⟩, PartialFieldEmb.equalizer_apply.2 ⟨⟨⟨Z, trivial, z⟩, φ.toFieldEmbedding.range_self _⟩, ?_⟩⟩
    · rw [← show i.toFieldEmbedding Y = t _ from y, SitedFieldEmbedding.transfer_apply]; exact j.neutral_iff.2 (i.neutral_iff.1 (y ▸ (h (C.isClosure_base.1.le (E.incl_mem _))).1))
    · rw [SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.invOn_apply, ← show i.toFieldEmbedding Z = φ.toFieldEmbedding _ from z, SitedFieldEmbedding.transfer_apply]; exact e
  choose F σ k using this
  have all {ι : Type} [Finite ι] (X : E.lin.Sub ι) := ((eventually_mem X).filter_mono (Ultrafilter.of_le _)).mono fun s h => h _ (k s)
  obtain ⟨ρ, lim⟩ := exists_limit _ σ t fun X => (all X).mono fun _ h => h.1.1
  obtain ⟨ρ', lift⟩ := ((constants L).incl.upow _).exists_lift ρ fun _ _ X => by
    obtain ⟨Y, _, e, l⟩ := lim X
    rw [SitedFieldEmbedding.range_uprod, SubField.range_incl, e]
    exact SubField.uprod_ultralimit (((all X).and l).mono fun _ h => h.2 ▸ h.1.1.2)
  refine ⟨_, _, .ofLin ρ', fun c => ((constants L).incl.upow _).eq_iff.1 ?_⟩
  have n := (constants L).incl_mem c; have m : E _ := C.old.constants_le n
  have fix : t (E.toLin ((constants L).incl c)) = φ.toFieldEmbedding ((constants L).incl c) := .trans
    (by simp only [Closure.far_apply, C.move_const _ _ n, Closure.germ_const]; exact congrArg (τ <| udiag _ _ ·) (E.incl_toLin m)) (h (C.isClosure_base.1.le m)).2
  obtain ⟨Y, _, e, l⟩ := lim (E.toLin ((constants L).incl c))
  rw [PartialFieldEmb.ofLin_apply, lift, e, SitedFieldEmbedding.uprod_udiag]
  refine ultralimit_congr₄ (((all (E.toLin ((constants L).incl c))).and l).mono fun _ h => ?_)
  simpa only [h.2, fix, SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.invOn_apply, E.incl_toLin m] using (PartialFieldEmb.equalizer_apply.1 h.1.2).2

theorem movable_base : Movable (SubField.inclusion C.old.constants_le) := fun _ 𝒱 => by
  obtain ⟨J, 𝒲, ρ, fix⟩ := exists_point C
  let k := constants L
  let τ (n : ℕ) : SitedFieldEmbedding C.old.field.lin _ := PartialFieldEmb.toSitedFieldEmbedding (N := C.old.field) (ρ.comp (C.old.cover.act (line.real n)) fun _ _ _ => C.old.cover.act.mem _)
  have eq {ι : Type} [Finite ι] n (X : Lin.Sub _ ι) : τ n X = ρ (C.old.cover.act (line.real n) (C.old.field.incl X)) := rfl
  have far : Tendsto (fun n : ℕ => line.real n) (hyperfilter ℕ) (cocompact line) := line.isometry_real.isClosedEmbedding.tendsto_cocompact.comp
    ((tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop).mono_right atTop_le_cocompact)
  have const {ι : Type} [Finite ι] (u) (c : k.lin.Sub ι) : C.old.cover.act u (k.incl c) = k.incl c := Acts.const _ u (k.incl_mem c)
  refine ⟨_, _, inferInstance, (flat (hyperfilter ℕ) 𝒲 _).comp (.ulim _ τ), fun c => by simp [eq, k, const, fix], fun X c => ?_⟩
  have m := C.old.field.incl_mem X
  rw [SitedFieldEmbedding.comp_apply, ← flat_ultrapower_ultrapower, ← flat_udiag, ← Hom.map_inf, Emb.rk_eq, SitedFieldEmbedding.ultralimit_apply, SitedFieldEmbedding.uprod_ultralimit, ← ulim_const_eq_ultrapowerDiagonal (udiag 𝒲 _ c), ← ultralimit_inf,
    ← (C.old.field.incl.upow 𝒱).rk_eq]
  let j := (k.incl.upow 𝒱).upow 𝒲
  refine rk_ultralimit_eq (((tendsto_rk ((j.comp ((udiag 𝒱 _).upow 𝒲)).compPartialFieldEmb ρ) (((udiag 𝒲 _).comp (udiag 𝒱 L)).toPartialFieldEmb _) (fun Y n => ?_) m
    (c := j (udiag _ _ c)) fun u => ?_).comp far).congr fun n => ?_)
  · obtain ⟨Y, rfl⟩ := k.exists_incl n; simp [k, fix, j]
  · obtain ⟨c, _, rfl⟩ := exists_ultralimit_eq c
    have e i : rk (C.old.cover.act u (C.old.field.incl X) ⊓ k.incl (c i)) = rk (C.old.field.incl X ⊓ k.incl (c i)) := by
      have n := C.old.constants_le (k.incl_mem (c i))
      rw [← (C.old.cover.act u).rk_eq (Class.inf _ m n), (C.old.cover.act u).map_inf m n, const]
    have := (tendsto_rk_ultralimit 𝒱 _).congr e |> rk_ultralimit_eq
    rw [show j (udiag _ _ (ulim 𝒱 c)) = udiag _ _ (k.incl.upow 𝒱 (ulim 𝒱 c)) by simp [j], SitedFieldEmbedding.toPartialFieldEmb_apply, SitedFieldEmbedding.comp_apply, ← Hom.map_inf, Emb.rk_eq]
    simpa [← Emb.rk_eq] using this.symm
  · rw [← j.rk_eq, Hom.map_inf]; rfl

theorem swaps : (SubField.inclusion (Θ.constants_le.trans C.le)).range.Swaps ⊤ :=
  .of_image C.field.incl ((SubField.Swaps.of_hasSwaps (k := constants L) Large.swaps).mono
    (fun _ _ X n => ⟨_, SitedFieldEmbedding.range_self _ ((constants L).toLin X), by simpa using (constants L).incl_toLin n⟩) le_rfl)

theorem movable : Movable (SubField.inclusion (Θ.constants_le.trans C.le)) := by
  have r := Integers.rich (le_refl (constants L))
  have := r.isRich_lin; have := (Integers.rich C.old.constants_le).isRich_lin
  have e : SubField.inclusion (Θ.constants_le.trans C.le) = (SubField.inclusion C.isClosure_base.1.le).comp (SubField.inclusion C.old.constants_le) :=
    SitedFieldEmbedding.ext fun _ _ _ => C.field.incl.eq_iff.1 (by simp)
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := C.isClosure_base.1
  have g : IsGaloisExt (SubField.inclusion C.isClosure_base.1.le).range ⊤ := SubField.IsGalois.top ⟨G, _, _, ‹_›, ‹_›, ‹_›, E.action, E.faithful_action, E.fixed_action.trans <|
    SubField.ext fun _ _ X => ⟨fun m => (C.old.field.exists_incl m).imp fun _ h => ⟨trivial, C.field.incl.eq_iff.1 (by simpa using h)⟩, by rintro ⟨_, -, rfl⟩; simp⟩⟩
  exact e ▸ Movable.galois (movable_base C) (Remote.isClosure_lin (largeExtensions.closed L) r) g (e ▸ swaps C)

end RankTwoForms.Hybrid.EigenvalueCorrelation.Copies
