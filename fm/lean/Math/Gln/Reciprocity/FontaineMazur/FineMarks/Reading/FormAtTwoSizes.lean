import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.JointBarycentres
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.ResidueDigitHalves
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.RealScalarAction
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.Reading

noncomputable section

open Function Set Real NumberField FontaineMazurTheory.Traces FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Fine.Elements

variable {I : Type*} {S : Scale I} {M : I → Model} {β : ∀ i, (M i).Pairing} (E : Elements S β) (m m' : S.Marked M)
  {B : Base} {V : Type} [AddCommGroup V] [Module B.Adic V] [Module.Finite B.Adic V] (k : I → ℕ)
  (ψ : ∀ i p, (M i).Place p → V) (e : ∀ i p, (M i).Place p → V →ₗ[B.Adic] B.Adic)
  (c c' : ∀ i p, (M i).Place p → B.Space)

def IsFormOf (l : (E.El fun i => B.Level V (k i)) →+ E.El fun i => B.Digits (k i)) : Prop :=
  ∃ Z, m.IsLower Z (fun i p v => range fun a => (B.along (k i) (ψ i p v) a, B.mul (c i p v) (k i) (k i) a)) ∧
    S.IsCrudeSubgroup₂ Z ∧ ∀ x r, E.pair x r ∈ E.group Z ↔ l x = r

def IsVectorOf (u : (E.El fun i => B.Digits (k i)) →+ E.El fun i => B.Level V (k i)) : Prop :=
  ∃ Z, m.IsUpper Z (fun i p v => almostKer fun x : B.Level V (k i) × B.Digits (k i) =>
      B.atLevel (k i) (e i p v) x.1 - B.mul (c i p v) (k i) (k i) x.2) ∧
    S.IsCrudeSubgroup₂ Z ∧ ∀ x z, E.pair x z ∈ E.group Z ↔ u z = x

variable {E m m' k ψ e c c'} [∀ i, (β i).IsLocal] [Module.Free B.Adic V]

open Scale

variable (k) in
theorem halves_mul (mild : ∀ x : m.Choice, S.Mild fun i => c i _ (x.v i)) :
    Halves m (fun i p v => B.mul (c i p v) (k i) (k i)) (fun i p v => B.mul (c i p v) (2 * k i) (2 * k i))
      (fun i => lowHalf B (k i)) (fun i => topHalf B (k i)) (fun i => B.shift (k i) (2 * k i)) fun i => B.shift (2 * k i) (k i) :=
  ⟨S.isAlmostHom_lowHalf B k, S.isAlmostHom_topHalf B k, fun _ => shift_lowHalf B, fun _ => topHalf_shift B,
    fun _ => isAlmostHom_mul .., fun _ => isAlmostHom_mul .., fun x => (mild x).close_lowHalf k, fun x => (mild x).close_topHalf k⟩

section

variable (E B k) [S.Moderate fun i => B.Digits (k i)] [S.Moderate fun i => B.Digits (2 * k i)]

theorem top_low (z) : E.inducedElementHom (fun i => topHalf B (k i)) (E.inducedElementHom (fun i => lowHalf B (k i)) z) = 0 := by
  rw [E.inducedElementHom_comp (S.isAlmostHom_topHalf B k) (S.isAlmostHom_lowHalf B k), E.almostHomMap_eq_zero_of_fewValues (S.fewValues_topHalf_lowHalf B k)]
  rfl

variable {E B k}

theorem Triangular.rank_sub_mul_le {e₁ e₂} [E.IsDefHom e₁] [E.IsDefHom e₂] {b : I → B.Space} (hb : S.Mild b)
    (h : E.Triangular (E.inducedElementHom fun i => lowHalf B (k i)) (E.inducedElementHom fun i => topHalf B (k i)) e₁ e₂) :
    2 * E.rank (e₁ - E.mul k b) ≤ E.rank (e₂ - E.mul (fun i => 2 * k i) b) := by
  have low := S.isAlmostHom_lowHalf B k
  have top := S.isAlmostHom_topHalf B k
  have one := S.isAlmostHom_mul b k k
  have two := S.isAlmostHom_mul b (fun i => 2 * k i) fun i => 2 * k i
  refine (h.sub ⟨fun z => ?_, fun z => ?_⟩).rank_le
    (LeftInverse.injective (g := E.map fun i => B.shift (2 * k i) (k i)) fun z => ?_)
    (fun z => ⟨E.map (fun i => B.shift (k i) (2 * k i)) z, ?_⟩) (E.top_low B k)
  · rw [mul, mul, E.inducedElementHom_comp two low, E.inducedElementHom_comp low one, E.almostHomMap_congr_of_close (low.comp one) (hb.close_lowHalf k)]
  · rw [mul, mul, E.inducedElementHom_comp top two, E.inducedElementHom_comp one top, E.almostHomMap_congr_of_close (top.comp two) (hb.close_topHalf k)]
  · simp only [E.map_almostHomMap low, shift_lowHalf, inducedElementHom_id]
  · simp only [E.almostHomMap_map top, topHalf_shift, inducedElementHom_id]

end

theorem rank_halve (bounded : S.Bounded fun i => k i) {l₁ l₂ u₁ u₂ Y Y'} {b : I → B.Space}
    (hl₁ : E.IsFormOf m k ψ c l₁) (hl₂ : E.IsFormOf m (fun i => 2 * k i) ψ c l₂)
    (hu₁ : E.IsVectorOf m' k e c' u₁) (hu₂ : E.IsVectorOf m' (fun i => 2 * k i) e c' u₂)
    [E.IsDefHom l₁] [E.IsDefHom l₂] [E.IsDefHom u₁] [E.IsDefHom u₂]
    (primitive : ∀ i p v, ∃ l : V →ₗ[B.Adic] B.Adic, l (ψ i p v) = 1) (onto : ∀ i p v, Surjective (e i p v))
    (mild : ∀ x : m.Choice, S.Mild fun i => c i _ (x.v i)) (mild' : ∀ x : m'.Choice, S.Mild fun i => c' i _ (x.v i))
    (hb : S.Mild b)
    (hY : m.IsLower Y fun i p v => range fun a => B.along (2 * k i) (ψ i p v) (B.mul 1 (k i) (2 * k i) a))
    (hY' : m'.IsUpper Y' fun i p v => almostKer fun f =>
      B.mul (B.radix ^ k i / B.radix ^ (2 * k i)) (2 * k i) (k i) (B.atLevel (2 * k i) (e i p v) f))
    (crude : S.IsCrudeSubgroup₂ Y) (obj58 : S.IsCrudeSubgroup₂ Y') (same : E.group Y = E.group Y')
    (apart : ∀ x ∈ E.group Y, E.map (fun i => B.shift (M := V) (2 * k i) (k i)) x = 0 → x = 0)
    (lift : ∀ y, ∃ x ∈ E.group Y, E.map (fun i => B.shift (M := V) (2 * k i) (k i)) x = y) :
    2 * E.rank (l₁.comp u₁ - E.mul k b) ≤ E.rank (l₂.comp u₂ - E.mul (fun i => 2 * k i) b) := by
  have twice : S.Bounded fun i => (2 * k i : ℕ) := by simpa using bounded.const_mul 2
  have := bounded.moderate_level B V
  have := bounded.moderate_level B B.Adic
  have := twice.moderate_level B V
  have := twice.moderate_level B B.Adic
  have le i : k i ≤ 2 * k i := by omega
  obtain ⟨L₁, hl₁, _, gl₁⟩ := hl₁
  obtain ⟨L₂, hl₂, _, gl₂⟩ := hl₂
  obtain ⟨U₁, hu₁, _, gu₁⟩ := hu₁
  obtain ⟨U₂, hu₂, _, gu₂⟩ := hu₂
  have surj i p v := B.atLevel_surjective (n := k i) (onto i p v)
  have form := (halves_mul k mild).form (red := fun i => B.shift (2 * k i) (k i)) (j := fun i => B.shift (k i) (2 * k i))
    hl₁ hl₂ hY (fun i p v => let ⟨l, h⟩ := primitive i p v; LeftInverse.injective (g := B.atLevel _ l) fun a => by simp [h])
    (fun _ _ _ => B.shift_along _) (fun _ _ _ => B.shift_along _) gl₁ gl₂
  have first := (halves_mul k mild').first (j := fun i => B.shift (k i) (2 * k i)) hu₁ hu₂ gu₁ gu₂ surj hY'
    fun _ _ _ => B.atLevel_shift _
  have last := (halves_mul k mild').last (red := fun i => B.shift (2 * k i) (k i)) hu₁ hu₂ gu₁ gu₂ surj
    (fun i => B.shift_surjective (le i)) fun _ _ _ => B.atLevel_shift _
  refine (triangular_comp (fun y mem => ?_) lift (E.top_low B k) form (same ▸ first) fun z => ?_).rank_sub_mul_le hb
  · exact (map_eq_zero_iff _ (E.map_injective fun i => B.shift_injective (le i))).1
      (apart _ mem (E.map_map_eq_zero (fun i a => (B.shift_eq_zero_iff (two_mul _).symm).2 ⟨a, rfl⟩) _))
  · rw [last, sub_self]
    exact zero_mem _

theorem comp_eq_mul (bounded : S.Bounded fun i => k i) {l u} (hl : E.IsFormOf m k ψ c l)
    (hu : E.IsVectorOf m' k e c' u) (e₀ : V →ₗ[B.Adic] B.Adic) (ψ₀ : I → V) {ω ω' : I → B.Space} {a₀ : I → 𝓞 B.E}
    (hω : S.Mild ω) (hω' : S.Mild ω') (ha₀ : S.Mild fun i => B.emb (a₀ i)) (value : ∀ i, algebraMap _ _ (a₀ i) = e₀ (ψ₀ i))
    (form : ∀ x : m.Choice, ∃ (a : I → 𝓞 B.E) (d : I → ℕ), (S.Mild fun i => B.emb (a i)) ∧ (S.Small fun i => log (d i)) ∧
      ∀ i, 0 < d i ∧ algebraMap _ _ (a i) = d i * e₀ (ψ i _ (x.v i)) ∧ d i * c i _ (x.v i) = ω i * B.emb (a i))
    (vector : ∀ x : m'.Choice, ∃ a : I → 𝓞 B.E, (S.Mild fun i => B.emb (a i)) ∧
      ∀ i, algebraMap _ _ (a i) = e i _ (x.v i) (ψ₀ i) ∧ c' i _ (x.v i) = B.emb (a i) * ω' i) :
    l.comp u = E.mul k fun i => ω i * (B.emb (a₀ i) * ω' i) := by
  have := bounded.moderate_level B V
  have := bounded.moderate_level B B.Adic
  obtain ⟨L, hl, _, gl⟩ := hl
  obtain ⟨U, hu, _, gu⟩ := hu
  have left x : E.mul k ω (E.map (fun i => B.atLevel (k i) e₀) x) = l x := by
    have hom := (S.isAlmostHom_mul ω k k).comp (isAlmostHom fun i => B.atLevel (k i) e₀)
    have := hl.inducedElementHom_eq_of_close (hom.comp isAlmostHom_fst) isAlmostHom_snd (fun x => by
      obtain ⟨a, d, ha, hd, h⟩ := form x
      simpa only [B.atLevel_along] using close_mul_fraction k ha hd h) ((gl x _).2 rfl)
    rwa [← E.inducedElementHom_comp hom isAlmostHom_fst, almostHomMap_fst, almostHomMap_snd, fst_pair, snd_pair, ← E.almostHomMap_map (isAlmostHom_mul ω k k)] at this
  have right z : u z = E.map (fun i => B.along (k i) (ψ₀ i)) (E.mul k ω' z) := by
    have hom := (isAlmostHom fun i => B.along (k i) (ψ₀ i)).comp (S.isAlmostHom_mul ω' k k)
    have := hu.inducedElementHom_mem_of_within (E := E) (hom.prod isAlmostHom_id) (fun x => by
      obtain ⟨a, ha, h⟩ := vector x
      exact (isAlmostHom_sub (isAlmostHom fun i => B.atLevel (k i) (e i _ (x.v i)))
        (isAlmostHom_mul (fun i => c' i _ (x.v i)) k k)).within_ker.2
        ((ha.close_smul_mul (k := k) (fun _ z => z) ω' k).few.of_eq fun i z => by rw [B.atLevel_along, (h i).1, (h i).2])) z
    rwa [E.almostHomMap_prod hom isAlmostHom_id, inducedElementHom_id, gu, ← E.map_almostHomMap (isAlmostHom_mul ω' k k)] at this
  ext z
  rw [AddMonoidHom.comp_apply, ← left, right, ← E.mul_mul k hω (ha₀.mul hω'), ← E.mul_mul k ha₀ hω', E.mul_emb]
  exact congrArg _ (E.map_map _ (fun i a => by rw [B.atLevel_along, value]; rfl) _)

end FontaineMazurTheory.Fine.Elements
