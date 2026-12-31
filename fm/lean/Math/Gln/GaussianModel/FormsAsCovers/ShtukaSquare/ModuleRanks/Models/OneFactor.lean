import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.InvertibleConstants

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety FormsAsCovers.Blur.True Models
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal
variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {ν : ℝ} {τ τ' a b : ℚ} {𝓡 𝓡' : Graded ℚ X.Lim} {π π' : ℚ → ℚ → X.Lim → consts X.Lim}
  {𝔞 : Set (ℚ × X.Lim)} {s : X.Lim}

omit [NeZero d] in
theorem Models.conjugates_iff {k k' : (UltraPower K late)ˣ} {c c' : consts X.Lim} :
    od (units X k).1.1 * c = c' * od (units X k').1.1 ↔ (Base.self K X.F).odd k * value X c = value X c' * (Base.self K X.F).odd k' := by
  rw [← (UltraPower.map late (emb K X.F)).injective.eq_iff, map_mul, map_mul, ← coe_eq, ← coe_eq, odd_self, odd_self, map_oddEmbedding, map_oddEmbedding]; rfl

namespace IsModel
variable (h : IsModel X ν τ 𝓡 π)
include h

theorem extend (sub : 𝔞 ⊆ (sections X.Lim).all) (count : 𝔞.Countable) :
    ∃ π', IsModel X ν τ (generatedRing (𝓡.all ∪ 𝔞)) π' ∧ ∀ a b, ∀ s ∈ 𝓡.sec (b - a), π' a b s = π a b s := by
  have all := Set.union_subset (Graded.le_iff.1 h.le) sub
  obtain ⟨Φ, k, e⟩ := h.comes.extend (𝔟 := {0} ×ˢ consts X.Lim) (fun _ _ => rfl) (fun q m => section_eq_zero (all m)) count
    (fun q m t => keeps_self (by simpa using! sub m)) fun _ => id
  exact ⟨fun a b s => (value X).symm (Φ a b s), ⟨Graded.closure_le.2 (Set.union_subset all fun q m =>
    show q.2 ∈ sec X.Lim q.1 by rw [m.1, Rat.cast_zero]; exact const_mem m.2), by simpa using! k⟩, fun a b s m => by simp [e a b s m]⟩

theorem mono (le : 𝓡' ≤ 𝓡) : IsModel X ν τ 𝓡' π := ⟨le.trans h.le, h.comes.congr le fun _ _ _ _ => rfl⟩

theorem congr (e : ∀ a b, ∀ s ∈ 𝓡.sec (b - a), π' a b s = π a b s) : IsModel X ν τ 𝓡 π' := ⟨h.le, h.comes.congr le_rfl fun a b s m => congrArg _ (e a b s m)⟩

theorem zero (m : s ∈ 𝓡.sec (b - a)) (l : τ < a ∨ τ < b) : π a b s = 0 := (value X).map_eq_zero_iff.1 (h.comes.zero m l)

theorem truncate (l : τ' ≤ τ) : IsModel X ν τ' 𝓡 fun a b s => if b ≤ τ' then π a b s else 0 :=
  ⟨h.le, (h.comes.truncate (fun m l => section_eq_zero (h.le _ m) (sub_neg.2 l)) l).congr le_rfl fun _ _ _ _ => by simp [apply_ite (value X)]⟩

theorem isRep : IsRep 𝓡 π :=
  have k := h.comes.isRep fun m l => section_eq_zero (h.le _ m) (sub_neg.2 l)
  ⟨fun a b => (value X).injective ((k.add a b).trans (map_add ..).symm), fun a b => (value X).injective ((k.mul a b).trans (map_mul ..).symm)⟩

theorem rank (l : a ≤ τ) : ‖(π a a 1).1‖ = ν * max (a : ℝ) 0 ^ d := by
  obtain ⟨c, e, k, -⟩ := h.comes.exists_one a
  rw [coe_eq, OpHom.rank_map, e, norm_hom]; exact k l

theorem one_eq (a) : ∃ e ∈ consts X.Lim, (π a a 1).1 = od e :=
  let ⟨c, e, _⟩ := h.comes.exists_one a; ⟨_, ((value X).symm c).2, by rw [coe_eq, e, odd_self, map_oddEmbedding]; rfl⟩

theorem const (c : s ∈ consts X.Lim) (m : s ∈ 𝓡.sec 0) (a) : (π a a s).1 = ev s * π a a 1 := by
  obtain ⟨_, e, -, k⟩ := h.comes.exists_one a
  obtain ⟨c, rfl⟩ : ∃ c, UltraPower.map late (emb K X.F) c = s := c
  rw [coe_eq, coe_eq (π a a 1), e, k (by rwa [sub_self]) rfl, map_mul, map_ev]

theorem copy (g : 𝔖) (m : s ∈ 𝓡.sec (b - a)) (m' : g • s ∈ 𝓡.sec (b - a)) : (π a b (g • s)).1 = GaussianFoundations.TestsBoundedBy.spare g • (π a b s).1 := by
  rw [coe_eq, coe_eq (π a b s), h.comes.copy g m m', map_smul]

theorem lies : ∃ T : Set Site, T.Countable ∧ ∀ ⦃a b s S⦄, s ∈ 𝓡.sec (b - a) → Lies S s → Lies (even '' S ∪ odd '' T) (π a b s).1 :=
  h.comes.lies.imp fun _ => .imp_right fun k _ _ _ _ m l => by rw [coe_eq, OpHom.lies_iff]; exact k m l

theorem corner : ∃ T : Set Site, T.Countable ∧ ∀ p q : consts X.Lim, p * p = p → p ≠ 0 → Lies Tᶜ p.1 → q.1 = od p.1 →
    IsModel X (‖p.1‖ * ν) τ 𝓡 (fun a b s => q * π a b s) ∧ ∀ a b, ∀ s ∈ 𝓡.sec (b - a), Commute q (π a b s) := by
  refine h.comes.corner.imp fun T => .imp_right fun k p q idem ne off e => ?_
  rw [coe_eq p, OpHom.lies_iff] at off
  obtain ⟨k, comm⟩ := k (value X p) (by rw [← map_mul, idem]) (by simpa) off
  rw [coe_eq, coe_eq p, ← map_oddEmbedding] at e
  rw [odd_self, ← OpHom.injective _ e] at k comm
  exact ⟨⟨h.le, by simpa only [coe_eq p, OpHom.rank_map, map_mul] using k⟩, fun a b s m => (comm a b s m).of_map (value X).injective⟩

theorem len {Λ W Ω : Type} [Ring Λ] [AddCommGroup W] [Module Λ W] [Finite Ω] (G : Gauge Λ) (fin : G (⊤ : Submodule Λ W) ⊥ ≠ ∞)
    (ρ : consts X.Lim →+* Module.End Λ W) {Gen Rel : Set (ℚ × (Ω → X.Lim))} (mem : ∀ p ∈ Gen ∪ Rel, ∀ ω, p.2 ω ∈ 𝓡.sec p.1) (l : a ≤ τ) :
    G ((SubquotientModule₂.free ρ π).span Gen a) ((SubquotientModule₂.free ρ π).span Rel a) = .ofReal (ν / X.tower.v) * G (⊤ : Submodule Λ W) ⊥ *
      X.geometry.G (spanOf (fun t : ℚ => X.geometry.Γ t) Gen a) (spanOf (fun t : ℚ => X.geometry.Γ t) Rel a) := by
  obtain ⟨π', k, same⟩ := h.extend (Set.empty_subset _) Set.countable_empty
  have span {F} (sub : F ⊆ Gen ∪ Rel) : (SubquotientModule₂.free ρ π).span F a = (SubquotientModule₂.free ρ π').span F a :=
    biSup_congr fun p m => by simp only [fun ω => same (a - p.1) a _ (by simpa using mem p (sub m) ω)]
  rw [span Set.subset_union_left, span Set.subset_union_right, ← one_mul (G _ _)]
  have v := X.tower.v_pos; have pν := h.comes.pos
  refine len_eq (𝓢 := generatedRing (𝓡.all ∪ ∅)) (N := .free ρ π') ⟨⟨fun x y => by simp [k.isRep.add x y], fun x y => by simp [k.isRep.mul x y]⟩, by simp [SubquotientModule₂.Stable], by simp [SubquotientModule₂.Stable]⟩
    (over_Γ k.le) (fun Ω _ _ _ Z f => (exists_units (UltraPower.map late (emb K X.F)) Ω Z f).imp fun E => .imp_right fun h i j =>
      ⟨Graded.subset_closure (a := (0, _)) (.inr ⟨rfl, (h i j).1⟩), (h i j).2⟩) (fun ι _ q m => ?_) ?_
    (ENNReal.mul_ne_top (by finiteness) (X.geometry.ne_top (t := a) (Submodule.map_le_iff_le_comap.2 fun _ m => by simpa using m)))
    fun p m ω => Graded.subset_closure (a := (_, _)) (.inl (.inl (mem p m ω)))
  · let _ : Consts K K := ⟨.id _⟩
    choose z eq using fun i => UltraPower.mk_surjective late (q i).2
    have low (i) : a - (q i).1 ≤ τ := by linarith [not_lt.1 (mt (section_eq_zero (k.le _ (m i).1)) (m i).2)]
    obtain ⟨r, pr, len⟩ : ∃ r ≥ 0, Rk (X.tower.im (q none).2 (real fun _ => a - (q none).1)) (⨆ i : ι, X.tower.im (q i).2 (real fun _ => a - (q i).1)) = .ofReal r :=
      ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (Rk_ne_top ((X.tower.fg_Γ _).map _) _)).symm⟩
    refine le_of_le_of_eq ?_ (congrArg _ len.symm)
    simp only [← eq] at len
    obtain ⟨j, ⟨good, P, e, x, g⟩, wide⟩ := (((eventually_good X.tower (.self K X.F) pν).and k.comes.frames).and (eventually_wide pν fun _ => close_of_Rk len.le pr)).exists
    replace g (i) := g (Graded.mem_sub (m i).1 a) (low i) l
    simp only [← eq] at g
    have := len_range_le G fin (ρ.comp (value X).symm.toRingHom) <| (wide.inherit (K := K) (fun _ => rfl) good.fine (x _ (low none)) fun i : ι => x _ (low i)).exists_eq
      (good.embeds x l).od.eq_zero (g none) (fun i : ι => g i) (x _ (low none)).share fun i : ι => (x _ (low i)).share
    simpa [image, eq, ENNReal.ofReal_mul' pr, mul_right_comm] using this
  · have := len_range G fin (ρ.comp (value X).symm.toRingHom) (value X (π' a a 1))
    rw [← (UltraPower.map late (emb K X.F)).rank_map, ← coe_eq, k.rank l] at this
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply] at this
    change 1 * G (Submodule.map (ρ (π' a a 1)) ⊤) ⊥ = _ * X.geometry.G (X.geometry.times 1 (X.geometry.Γ a)) ⊥
    rw [one_mul, Submodule.map_top, ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top fin (G.mono_left le_top)), this, Space.times_one, Models.len_Γ,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal fin, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp

theorem unique (h' : IsModel X ν τ 𝓡 π') : ∃ k, Conjugates 𝓡.all k (fun a b s => (π a b s).1) fun a b s => (π' a b s).1 :=
  let ⟨k, e⟩ := h.comes.unique h'.comes; ⟨(units X <| k ·), fun _ _ _ m => conjugates_iff.2 (e m)⟩

theorem conj {k} (e : Conjugates 𝓡.all k (fun a b s => (π a b s).1) fun a b s => (π' a b s).1) : IsModel X ν τ 𝓡 π' := by
  obtain ⟨k, rfl⟩ := (units X).surjective.comp_left k
  exact ⟨h.le, h.comes.conj k fun _ _ _ m => conjugates_iff.1 (e m)⟩

theorem map {γ : ℕ → X.F →ₒ X.F} {auto : ∀ n, IsAuto K (γ n)} {c : ℚ} {pos : 0 < c} (above : ∀ n, X.tower.Above (X.tower.map (auto n) pos))
    (e : ∀ a b, ∀ s' ∈ 𝓡'.sec (b - a), ∃ s ∈ 𝓡.sec (c * b - c * a), termwise γ s = s' ∧ termwise γ (π (c * a) (c * b) s).1 = (π' a b s').1) :
    IsModel X (ν * c ^ d) (τ / c) 𝓡' π' := by
  choose χ const using fun n => exists_const_hom (auto n)
  refine ⟨fun a s' m => ?_, h.comes.map above (φ := γ) (ψ := χ) (fun _ _ => rfl) const fun a b s' m => ?_⟩
  · obtain ⟨s, i, rfl, -⟩ := e 0 a s' (by simpa)
    exact Tower.termwise_mem above (by convert! section_mem (h.le _ i) using 2; ext; simp [real, Rat.smul_def])
  obtain ⟨s, i, x, y⟩ := e a b s' m
  refine ⟨_, _, s, i, rfl, rfl, x, (UltraPower.map late (emb K X.F)).injective ?_⟩
  rw [← coe_eq, ← y, coe_eq]
  obtain ⟨z, e⟩ := UltraPower.mk_surjective late (value X (π (c * a) (c * b) s))
  simp only [← e, termwise_mk, UltraPower.map_mk, const]

theorem smul {𝔾 : Type} [Group 𝔾] [X.Acts 𝔾] (g : ℕ → 𝔾) (m : ∀ a, ∀ s ∈ 𝓡'.sec a, g • s ∈ 𝓡.sec a) : IsModel X ν τ 𝓡' fun a b s => π a b (g • s) := by
  let A : X.Acts 𝔾 := ‹_›
  have auto (g) : IsAuto K (A.hom g) := ⟨⟨.id _, A.const g⟩, (A.hom g⁻¹).toRingHom, .id _, A.const _, fun s => (A.mul ..).symm.trans (by rw [inv_mul_cancel, A.one])⟩
  simpa using h.map (𝓡' := 𝓡') (π' := fun a b s => π a b (g • s)) (fun n => A.above (g⁻¹ n) (auto _)) fun a b s i => by
    simp only [one_mul]; exact ⟨_, m _ s i, inv_smul_smul g s, (X.symmetric 𝔾).1.const g⁻¹ (π ..).2⟩

theorem fastSubsequence (sub : 𝔞 ⊆ 𝓡.all) (count : 𝔞.Countable) : ∀ᶠ j in Steady.fast, ∀ 𝓡' π', IsModel X ν τ 𝓡' π' → Prod.map id (Steady.fastSubsequence j) '' 𝔞 ⊆ 𝓡'.all →
    ∃ k, Conjugates 𝔞 k (fun a b s => Steady.fastSubsequence j (π a b s).1) fun a b s => (π' a b (Steady.fastSubsequence j s)).1 := by
  have := count.to_subtype
  have comm (c : consts X.Lim) : ∀ᶠ j in Steady.fast, Steady.fastSubsequence j c.1 = ((value X).symm (Steady.fastSubsequence j (value X c))).1 := by
    obtain ⟨z, e⟩ := UltraPower.mk_surjective late (value X c)
    filter_upwards [Steady.jump_mk fun _ => z, Steady.jump_mk fun _ m => emb K X.F (z m)] with j a b
    simp only [coe_eq c, coe_value_symm, ← e, Steady.fastSubsequence, UltraPower.map_mk, a, b]
  filter_upwards [h.comes.fastSubsequence sub count, eventually_countable_forall.2 fun q : ℚ × ℚ × 𝔞 => comm (π q.1 q.2.1 q.2.2.1.2)] with j k comm 𝓡' π' h' mem
  obtain ⟨k, e⟩ := k _ _ h'.comes mem
  exact ⟨(units X <| k ·), fun a b s m => (congrArg _ (comm (a, b, ⟨_, m⟩))).trans (conjugates_iff.2 (by simpa using e m))⟩

end IsModel

theorem exists_model (pos : 0 < ν) (pτ : 0 ≤ τ) (small : ν * τ ^ d < 1) (sub : 𝔞 ⊆ (sections X.Lim).all) (count : 𝔞.Countable) :
    ∃ π, IsModel X ν τ (generatedRing 𝔞) π := by
  obtain ⟨Φ, h⟩ := exists_trivial X.tower (.self K X.F) (p := id) (fun _ _ => rfl) pos pτ small
  obtain ⟨π, k, -⟩ := IsModel.extend (π := fun a b s => (value X).symm (Φ a b s)) ⟨Graded.closure_le.2 (Set.empty_subset _), by simpa using h⟩ sub count
  exact ⟨π, k.mono (Graded.closure_mono (Set.union_subset_union_left _ Set.subset_union_right))⟩

end FormsAsCovers.Blur.ModuleRanks
