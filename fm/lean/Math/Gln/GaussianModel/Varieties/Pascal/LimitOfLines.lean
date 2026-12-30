import Gln.GaussianModel.Varieties.Pascal.Tripods
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Moduli GaussianFoundations.Nullstellensatz Lin.Sub Filter Topology Set
open Maass (ulim udiag FieldUltrapower HasLim)
open GaussianFoundations.Sheaf (box)
open RankTwoForms.Integers.Pascal (coord)

variable {Ω : Lin} [Tensor Ω] {ι α μ : Type} [Finite ι] [Finite α] {I : Type} (𝒰 : Ultrafilter I) {ε : ℝ}

section
variable {E : I → Lin} [∀ i, Tensor (E i)]

instance (e) (X : ∀ i, (E i).Sub ι) [HasLim X] : HasLim fun i => along e (X i) := let ⟨_, c, o⟩ := HasLim.exists_on X; .of_on (c.image e) fun i => on_image (o i)

theorem along_ultralimit (e) (X : ∀ i, (E i).Sub ι) [HasLim X] : along e (ulim 𝒰 X) = ulim 𝒰 fun i => along e (X i) := by
  obtain ⟨S, c, o⟩ := HasLim.exists_on X
  obtain ⟨g, a, b⟩ := ((agrees e c).and (eventually_along e (ulim 𝒰 X))).exists
  simp [b, along_eq (o _) a]

theorem tendsto_meet_ultralimit (l : α → Site) (A : ∀ i, α → (E i).Sub Unit) (K : ∀ i, (E i).Sub α) [∀ a, HasLim (A · a)] [HasLim K] :
    Tendsto (fun n => meet l (A n) (K n)) 𝒰 (𝓝 (meet l (fun a => ulim 𝒰 (A · a)) (ulim 𝒰 K))) := by
  simpa [meet, along_ultralimit, box_eq] using Maass.tendsto_rk_ultralimit 𝒰 fun n => (Lin.Sub.pi fun a => leg (l a) (A n a)).reindex (Equiv.prodPUnit α) ⊓ base (K n)

theorem Alike.ulim {A B : ∀ i, μ → (E i).Sub Unit} [∀ a, HasLim (A · a)] [∀ a, HasLim (B · a)] (h : ∀ᶠ n in 𝒰, Alike ε (A n) (B n)) :
    Alike ε (fun m => ulim 𝒰 (A · m)) fun m => ulim 𝒰 (B · m) := by
  constructor <;> intro α _ m k K <;> obtain ⟨K, _, rfl⟩ := Maass.exists_ultralimit_eq K <;>
    refine le_of_tendsto_of_tendsto (tendsto_meet_ultralimit 𝒰 _ _ K) ((tendsto_meet_ultralimit 𝒰 _ _ K).add_const _) (h.mono fun _ h => ?_)
  exacts [h.1 m k _, h.2 m k _]

end

theorem Starts.type_eq {V : Rough Ω ι} {i} (s : Starts V i) {S : Set Site} (c : S.Countable) (o : V.In (On S)) {p : Pattern α} (one : p.t = 1) (K) :
    V.type p K = meet (fun _ => 0) (fun a => (V.step (p.step a)).comap (coord i)) K := by
  obtain ⟨g, k⟩ := exists_on_compl c K
  rw [← V.type_perm p g, ← meet_perm g, o.type_eq p k, meet_one fun _ => On.indep_compl (Class.comap _ (o.mem_step _)) k]
  simp only [Rough.steps, one, inf_comm _ (V.A 1), starts_inf s]
  simp only [s.zero, s.one, excess_bot₂, rk_coord, rk_bot, mul_zero, sub_zero, rk_top, Nat.card_unique, Nat.cast_one, div_one]
  rw [← rk_map_eq (f := .pull (·, i)) (by simp [-Lin.Sub.mem_map, -Lin.Sub.mem_comap, mem_map_coord, funext_iff]; grind)]
  classical
  congr 1; ext x; rw [Lin.Sub.mem_map]; simp [-Lin.Sub.mem_map, -Lin.Sub.mem_comap, mem_map_coord]
  refine ⟨by rintro ⟨y, h, rfl⟩; exact ⟨(h.1 · |>.1), h.2 i⟩, fun h => ⟨fun q => if q.2 = i then x q.1 else 0, ⟨by simp_all, fun j => ?_⟩, by simp⟩⟩
  by_cases j = i <;> simp [*, ← Pi.zero_def]

theorem shadow_mem [Complete Ω] {k : SubField Ω} (packs : k.HasPackings) {τ : TripodRankType Ω} {B : μ → (FieldUltrapower 𝒰 Ω).Sub Unit} (r : InvariantExpression Ω ι) (super : Supermodular (τ r.p) 0 1)
    (const : invariants (k.image (udiag 𝒰 Ω)) B ≤ k.image (udiag 𝒰 Ω)) {A} (mem : ∀ a, formulas (k.image (udiag 𝒰 Ω)) B (leg 0 (A a)))
    (type : ∀ K, τ r.p K = meet (fun _ => 0) A (udiag 𝒰 Ω K)) (rel : k r.rel) (s) : k (r.shadow τ s) := by
  have lat := Flag.isLat_class (ι := ι) (k.toClass ⊓ On r.S)
  obtain ⟨E, h⟩ := (r.supermodular super).exists_shadow lat ((k.closed ι).inter (On.closed _ ι))
  suffices IsShadow (On r.S ·) (r.meet τ) E by rw [InvariantExpression.shadow, this.shadowOf_eq]; exact (h.mem s).1
  obtain ⟨T, t, o⟩ := exists_on r.rel
  obtain ⟨Φ, p, m, off⟩ := Class.Ample.exists_packing ⟨⟨k.closed, k.perm_mem⟩, packs⟩ r.κ (r.countable.union t)
  generalize udiag 𝒰 Ω = d at *
  replace p := (p.hom d.toHom).hom base.toHom
  let Y := pack (packAlong ι (base (d Φ))) (eval (fun _ => 0) A (d r.rel))
  have e {Z} (z : On r.S Z) : rk (Y ⊓ base (d Z)) = r.meet τ Z := by
    have : eval (fun _ => 0) A (d r.rel) ⊓ (base (d Z)).left r.κ = eval (fun _ => 0) A (d (r.rel ⊓ (Z.left r.κ).comap .snd)) := by
      simp [eval, relImage, ← inf_assoc, map_inf_comap]
    have apart {κ : Type} [Finite κ] {X : Ω.Sub κ} (x : On (r.S ∪ T) X) : Indep (base (d X)) (base (d Φ)) :=
      On.indep (on_image (d.on x)) (on_image (d.on off)) ((disjoint_image_iff (part _).injective).2 disjoint_compl_right)
    rw [← p.pack_left (apart (On.inl z)), ← (p.along ι).pack_inf, this, p.rk_packAlong, rk_eval]
    · simp only [InvariantExpression.meet, TripodRankType.rank, type, ← Hom.map_map, ← Hom.map_comap, Emb.rk_eq]
    exact Class.relImage (Apart _) (apart (Class.inf _ (On.inr o) (Class.comap _ (Class.left _ (On.inl z)))))
      (box_mem fun _ => On.indep on_along on_along (disjoint_part (by simp)))
  refine (r.supermodular super).isShadow (Flag.isLat_class _) (h.mem · |>.2) fun s Z z => ?_
  rw [← e z, ← d.rk_eq Z]
  refine le_of_invariants (k := k.image d) (A := B) (Class.pack _ (Class.packAlong _ (formulas_base ⟨_, m, rfl⟩)) (Class.relImage _ (formulas_base ⟨_, rel, rfl⟩) (box_mem mem)))
    r.countable (fun X x o => ?_) (d.on z)
  obtain ⟨X, m, rfl⟩ : ∃ Y, k Y ∧ d Y = X := const x
  rw [e (d.on_iff.1 o), d.rk_eq]; exact h.max s ⟨m, d.on_iff.1 o⟩

end GaussianVarieties.Pascal
