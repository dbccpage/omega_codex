import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Height
import Gln.GaussianModel.MaassForms.Variety.Hull.Map
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {k F : SubField Ω} {k' F' : SubField Ω'} {Y : Ω.Sub Unit} {u x Λ θ : ℝ}

structure Ext (k F : SubField Ω) (k' : SubField Ω') where
  emb : PartialFieldEmb F Ω'
  le : k ≤ F
  const {ι : Type} [Finite ι] {X : Ω.Sub ι} : k X → k' (emb X)
  hull {N A : Ω.Sub Unit} {Λ : ℝ} : k N → F A → 0 ≤ Λ → rawHull k' Λ (emb N) (emb A) = rawHull k Λ N A

namespace Ext
variable (j : Ext k F k') {P : Pad Ω}

open Classical in
def pad (P : Pad Ω) : Pad Ω' := ⟨if F P.A then j.emb P.A else ⊥, P.κ, by split_ifs with h <;> simp [h, P.rk_lt, rk_bot], P.κ_pos⟩

theorem pad_A (h : F P.A) : (j.pad P).A = j.emb P.A := if_pos h

theorem pad_r (h : F P.A) : (j.pad P).r = P.r := by rw [Pad.r, j.pad_A h, j.emb.rk_eq h, Pad.r]

theorem cost (h : F P.A) (y : F Y) (l : 0 ≤ Λ) : (j.pad P).cost k' Λ (j.emb Y) = P.cost k Λ Y := by
  rw [Pad.cost, Pad.cost, j.pad_r h, j.pad_A h, pow_unit, pow_unit, ← j.hull k.top (Class.sup _ y h) (mul_nonneg l P.κ_pos.le), j.emb.map_top, j.emb.map_sup y h]
  rfl

theorem generates (h : F P.A) (y : F Y) : P.Generates k θ Y → (j.pad P).Generates k' θ (j.emb Y) := fun ⟨C, c, d⟩ => ⟨_, j.const c, by
  rw [pow_unit] at d
  rwa [j.pad_r h, j.pad_A h, pow_unit, ← j.emb.map_sup y h, ← j.emb.map_sup (j.le c) h, j.emb.dist_eq (Class.sup _ (j.le c) h) (Class.sup _ y h)]⟩

def frames (𝓐 : Frames k F) : Frames k' ⊤ where
  pad x := (𝓐.pad x).map j.pad
  neBot p := (𝓐.neBot p).map _
  mem _ := .of_forall fun _ => trivial
  off x _ c := eventually_map.2 <| ((𝓐.mem x).and (𝓐.off x c)).mono fun _ ⟨a, o⟩ => j.pad_A a ▸ j.emb.on a o
  tendstoCostBot₂ p l := tendsto_map' <| (𝓐.tendstoCostBot₂ p l).congr' <| (𝓐.mem _).mono fun _ a => by simpa using (j.cost a (Class.bot _) (p.le.trans l)).symm
  mul {x y p} x0 y0 e := by
    simp only [eventually_map] at e ⊢
    filter_upwards [𝓐.mul x0 y0 (e.and (𝓐.mem _)), 𝓐.mem x] with V e v
    filter_upwards [e, 𝓐.mem y] with P ⟨Q, ⟨h, q⟩, a, b⟩ p
    exact ⟨_, h, by rw [j.pad_A q, j.pad_A v, j.pad_A p, a, j.emb.map_sup v p], b⟩
  generates {x y θ} x0 y0 e := by
    simp only [eventually_map]
    filter_upwards [𝓐.generates x0 y0 e, 𝓐.mem x] with V e v
    filter_upwards [e, 𝓐.mem y] with P g p
    rw [j.pad_r v, j.pad_A v]; exact j.generates p v g
  knife w0 τ0 := by
    obtain ⟨D, D0, l, _, H⟩ := 𝓐.knife w0 τ0
    refine ⟨D, D0, l.map (j.emb ·), inferInstance, fun y a Λ b θ c => ?_⟩
    simp only [eventually_map]
    filter_upwards [H y a Λ b θ c] with K ⟨f, r, e⟩
    rw [j.emb.rk_eq f]
    exact ⟨trivial, r, (e.and (𝓐.mem y)).mono fun P ⟨h, p⟩ => ⟨by rw [j.cost p f (by linarith)]; exact h.1, j.generates p f h.2⟩⟩

theorem cost_tendsto_tilt_frameExtension [Complete Ω'] [Plenty k'] (𝓐 : Frames k F) (y : F Y) (u0 : 0 ≤ u) (x0 : 0 < x) :
    Tendsto (fun P : Pad Ω => P.cost k (x + u) Y) (𝓐.pad x) (𝓝 (x * (1 - rk Y) + (j.frames 𝓐).tilt u x (j.emb Y))) := by
  simpa [y] using (tendsto_map'_iff.1 ((j.frames 𝓐).cost_tendsto_corank_add_tilt u0 x0 (j.emb Y))).congr' ((𝓐.mem x).mono fun _ a => j.cost a y (by positivity))

@[simps] def toLin (le : k' ≤ F') (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, F X → F' (j.emb X)) : Ext k F (k'.preimage F'.incl) where
  emb := F'.toLin.comp j.emb m
  le := j.le
  const c := by simpa [m (j.le c)] using j.const c
  hull n a l := (unnormalisedHull_emb F'.toLin le (fun K => ⟨fun c => ⟨_, c, by simp⟩, by rintro ⟨K, c, rfl⟩; simpa [le c]⟩) (m (j.le n)) (m a) _).trans (j.hull n a l)

end Ext

theorem plenty [Complete Ω] (le : k ≤ F) (p : k.HasPackings) (s : k.Swaps F) : Plenty (k.preimage F.incl) :=
  have e : (k.preimage F.incl).image F.incl = k := le_antisymm ((SubField.gc _).l_u_le _) fun _ _ X x => by
    obtain ⟨Y, rfl⟩ := F.exists_incl (le x); exact ⟨Y, x, rfl⟩
  have s : (k.preimage F.incl).Swaps ⊤ := .of_image F.incl (s.mono e.ge F.range_incl.le)
  have r : (k.preimage F.incl).Rich := ⟨.of_image F.incl (p.mono e.ge), s.mono le_rfl le_top⟩
  ⟨r, fun _ => r.swaps_iff_le_exchangeable.1 s trivial⟩

theorem mem_of_pack {P : Class Ω} {Φ : Ω.Sub (ι ⊕ Unit)} {X : Ω.Sub ι} (p : IsPacking Φ) (n : P Φ) (i : Indep X Φ) (b : P (pack Φ X)) : P X := by
  rw [← p.pack_left i, ← (p.along ι).pack_inf_base]
  refine P.pack (P.packAlong n) ?_
  convert P.left (κ := ι) (P.unpack n b)
  ext; simp [p.packs.unpack_pack, forall_and]; exact fun _ => forall_comm

end RankTwoForms.Slopes
