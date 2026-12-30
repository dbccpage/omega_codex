import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.IdempotentUltrafilter
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.FarType
import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.RankPreservation
import Gln.GaussianModel.SteinbergForms.Legs.WeilGroups

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter Topology Sheets Lin.Sub

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] (C : TrueCover O) {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover O.codes.Θ Z} (le : N.field ≤ C.N.field)

def TrueCover.legField : SubField (LegField C.N) := (legs C.N).fst.range ⊔ ((legs C.N).snd.restrict le).range

variable (N) in
structure TrueCover.Mixed where
  κ : Type
  [finite : Finite κ]
  mat : GaussianFoundations.Mat κ Unit
  fst : O.L.Sub κ
  snd : O.L.Sub κ
  fst_mem : C.N.field fst
  snd_mem : N.field snd

attribute [instance] TrueCover.Mixed.finite

namespace TrueCover.Mixed
variable {C} (f : C.Mixed N)

def value : (LegField C.N).Sub Unit := ((legs C.N).fst f.fst ⊓ (legs C.N).snd f.snd).map f.mat

def eval (z : C.Z) : O.L.Sub Unit := (f.fst ⊓ C.N.act z f.snd).map f.mat

theorem parts_mem : C.legField le ((legs C.N).fst f.fst) ∧ C.legField le ((legs C.N).snd f.snd) :=
  ⟨SubField.sup_left ((legs C.N).fst.range_self f.fst_mem), SubField.sup_right (((legs C.N).snd.restrict le).range_self f.snd_mem)⟩

theorem value_mem : C.legField le f.value := (C.legField le).map ((C.legField le).inf (f.parts_mem le).1 (f.parts_mem le).2)

variable {le} in
theorem exists_near {B : (LegField C.N).Sub Unit} (h : C.legField le B) {ε : ℝ} (p : 0 < ε) : ∃ f : C.Mixed N, dist B f.value < ε :=
  let ⟨κ, _, m, Y, X, x, d⟩ := Closure.exists_mixed (i := (legs C.N).fst.toSitedFieldEmbedding) (x := (legs C.N).snd.restrict le) (A := B) 
    (sup_le_sup_right (a := (legs C.N).fst.range) (by rintro _ _ _ ⟨X, m, rfl⟩; obtain ⟨Y, rfl⟩ := C.N.field.exists_incl m; exact SitedFieldEmbedding.range_self (legs C.N).fst.toSitedFieldEmbedding Y) _ h) p
  ⟨⟨κ, m, _, X, C.N.field.incl_mem Y, x⟩, d⟩

include le

theorem eval_mem (z) : C.N.field (f.eval z) := C.N.field.map (C.N.field.inf f.fst_mem (C.N.act.mem z (le f.snd_mem)))

theorem continuous_eval : Continuous f.eval := by have := C.N.act.continuous (le f.snd_mem); unfold eval; fun_prop

theorem tends : Tends (remote C.Z) id f.eval f.value := ((Tends.fst tendsto_id f.fst_mem).inf tendsto_id (.snd tendsto_id (le f.snd_mem))).map tendsto_id _

end TrueCover.Mixed

open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {S : O.Stretch} {𝒱 𝒦 : Ultrafilter ℕ} {𝔊 : GroundField S 𝒱} {φ : Z} {P : Power 𝔊.K 𝒦}

include le in
theorem GroundField.Typical.exists_twist (h : 𝔊.Typical N φ) : ∃ (γ : Z) (z : C.Z), C.Z.pos z = Real.log ℓ ∧
    ∀ (j : ℕ) {ι : Type} [Finite ι] {X : O.L.Sub ι}, N.field X → 𝔊.leg N (N.act (φ ^ j) (N.act γ X)) = 𝔊.leg C.N (C.N.act (z ^ j) X) := by
  obtain ⟨f, r⟩ := Maass.Legs.exists_restricts C.N N le
  obtain ⟨⟨g, -, e⟩, z, rfl⟩ := And.intro (𝔊.exists_leg_eq r) (r.surjective φ)
  refine ⟨f g⁻¹, g⁻¹ * z * g⁻¹⁻¹, by simp [C.Z.pos_mul, ← h.pos, r.pos_eq], fun j _ _ X m => ?_⟩
  rw [← N.act.mul_apply _ _ m, ← e (N.act.mem _ m), ← map_pow, ← map_mul, r.act_eq _ m, ← C.N.act.mul_apply _ _ (le m), conj_pow, inv_inv]

structure Sheets.Fibre.TwoLegs (F : Fibre P) where
  φ : Z
  typical : 𝔊.Typical N φ
  sheet : Sheet N (𝔊.leg N) φ 𝒦
  lines : sheet.FromLines
  emb : PartialFieldEmb (C.legField le) P.V.K
  fst {ι : Type} [Finite ι] {X : O.L.Sub ι} : C.N.field X → emb ((legs C.N).fst X) = P.diag (𝔊.leg C.N X)
  snd {ι : Type} [Finite ι] {X X' : O.L.Sub ι} : N.field X → N.field X' → 𝔊.leg N X' = 𝔊.leg C.N X → emb ((legs C.N).snd X) = sheet.leg F X'

theorem Sheets.Fibre.exists_twoLegs (F : Fibre P) (h : 𝔊.Typical N φ) {y : Sheet N (𝔊.leg N) φ 𝒦} (lines : y.FromLines) :
    ∃ t : F.TwoLegs C le, t.φ = φ ∧ ∀ {P : Power 𝔊.K 𝒦} (F : Fibre P), t.sheet.leg F = y.leg F := by
  obtain ⟨γ, z, pos, e⟩ := h.exists_twist C le
  let s := (legs C.N).snd.restrict le
  obtain ⟨τ, a, b⟩ := PartialFieldEmb.exists_sup ((P.diag.compPartialFieldEmb (h.leg C.N)).comp (legs C.N).fst.symm fun _ _ _ => (legs C.N).fst.symm_mem)
    (((y.leg F).comp (N.act γ) fun _ _ _ => N.act.mem _).comp s.symm fun _ _ _ => s.symm_mem) (by
      rintro ι _ _ _ ⟨X, x, rfl⟩ ⟨Y, m, rfl⟩
      simp only [PartialFieldEmb.comp_apply, s.symm_apply_apply x, (legs C.N).fst.symm_apply_apply m]
      rw [inf_comm, inf_comm (s X)]
      refine tendsto_nhds_unique (y.type F (h.leg C.N Y) (N.act.mem γ x)) ((((legs C.N).tendsto m (le x)).comp (f := fun j : ℕ => z ^ j) ?_).congr fun j => ?_)
      · simpa [tendsto_comap_iff, Function.comp_def, pos] using tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos SteinbergRankThree.Bop.one_lt)
      have k := C.N.act.mem (z ^ j) (le x)
      rw [e j x, ← h.leg_apply, ← (h.leg C.N).map_inf m k, (h.leg C.N).rk_eq (C.N.field.inf m k)]; rfl)
  refine ⟨⟨φ, h, y, lines, τ, fun m => (a ((legs C.N).fst.range_self m)).trans (by simp [m]), fun {_ _ X X'} m k q => (b (s.range_self m)).trans ?_⟩, rfl, fun _ => rfl⟩
  have := e 0 m
  simp only [pow_zero, N.act.one_apply (N.act.mem γ m), C.N.act.one_apply (le m), ← q] at this
  simp only [PartialFieldEmb.comp_apply, s.symm_apply_apply m, ((h.leg N).eq_iff (N.act.mem γ m) k).1 this]

variable {C le} in
theorem Sheets.Fibre.TwoLegs.exists_mixed {F : Fibre P} (t : F.TwoLegs C le) {𝒥} (i : Closure.Idem 𝒥) {z} (pos : C.Z.pos z = Real.log ℓ) (f : C.Mixed N) :
    ∃ Y X, N.field X ∧ t.emb f.value = (P.diag Y ⊓ t.sheet.leg F X).map f.mat ∧
      Tendsto (fun j : ℕ => dist (𝔊.leg C.N (f.eval (z ^ j))) ((Y ⊓ 𝔊.leg N (N.act (t.φ ^ j) X)).map f.mat)) 𝒥 (𝓝 0) := by
  obtain ⟨⟨γ, w, p, e⟩, a, b⟩ := And.intro (t.typical.exists_twist C le) (f.parts_mem le)
  have m := N.act.mem γ f.snd_mem
  have x := le f.snd_mem
  refine ⟨𝔊.leg C.N f.fst, _, m, ?_, ?_⟩
  · rw [TrueCover.Mixed.value, t.emb.map_map _ ((C.legField le).inf a b), t.emb.map_inf a b, t.fst f.fst_mem,
      t.snd f.snd_mem m (by simpa only [pow_zero, N.act.one_apply m, C.N.act.one_apply x] using e 0 f.snd_mem)]
  have k (z) := ((C.N.act.continuous x).tendsto 1).comp (i.tendsto_ratio z)
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) (dist_self (C.N.act 1 f.snd) ▸ (k z).dist (k w))
  have M (z) := C.N.act.mem z x
  rw [e j f.snd_mem, Function.comp, Function.comp, ← (C.N.act (C.Z.real (Real.log ℓ) ^ j)).dist_eq (M _) (M _)]
  simp only [← C.N.act.mul_apply _ _ x, pos, p, inv_mul_cancel_right, ← t.typical.leg_apply, TrueCover.Mixed.eval]
  grw [(t.typical.leg C.N).map_map _ (C.N.field.inf f.fst_mem (M _)), (t.typical.leg C.N).map_inf f.fst_mem (M _), dist_map_le, dist_inf_inf, dist_self, zero_add, (t.typical.leg C.N).dist_eq (M _) (M _)]

end SteinbergForms
