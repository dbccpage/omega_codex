import Gln.GaussianModel.MaassForms.RemoteFields.Depth.LimitField
import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Constants
import Gln.GaussianModel.MaassForms.RemoteFields.Depth.RegularPlaces

namespace Maass.Remote
open GaussianFoundations Depth Filter Topology

instance reductions : Reductions := by
  refine ⟨fun {L} _ _ _ I 𝒱 v a l r h => ?_⟩
  have : l.NeBot := by obtain rfl | rfl := h <;> infer_instance
  let 𝒲 := (Ultrafilter.of l).bind fun h => 𝒱.map (h, ·)
  have le : 𝒲 ≤ l.curry (𝒱 : Filter I) := fun _ m => Ultrafilter.of_le l m
  have t : Tendsto id 𝒲 (l ×ˢ (𝒱 : Filter I)) := le.trans curry_le_prod
  have : Unbounded (𝒲 : Filter (ℝ × I)) := by
    obtain rfl | rfl := h
    exacts [⟨_, tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp t.fst)⟩, ⟨_, tendsto_nat_floor_atTop.comp t.fst⟩]
  have lim {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : I → L.Sub ι) : ∃ c,
      Tendsto (fun h => limUnder 𝒱 fun i => rkAt (v i) (h * a i) f (X i)) l (𝓝 c) ∧
      Steady (𝒲 : Filter (ℝ × I)) (fun j => j.1 * a j.2) (fun j b => rkAt (v j.2) b f (X j.2)) c := by
    set u := fun h : ℝ => limUnder 𝒱 fun i => rkAt (v i) (h * a i) f (X i)
    have k (h) : Tendsto _ _ (𝓝 (u h)) := tendsto_limUnder_rkAt ..
    have m : Monotone u := fun h h' l => le_of_tendsto_of_tendsto (k h) (k h') (r.mono fun i r => monotone_rkAt _ _ _ (mul_le_mul_of_nonneg_right l r.2.le))
    obtain ⟨c, lim⟩ : ∃ c, Tendsto u l (𝓝 c) := by
      obtain rfl | rfl := h
      exacts [⟨_, m.tendsto_nhdsGT 0⟩, ⟨_, tendsto_atTop_ciSup m ⟨_, Set.forall_mem_range.2 fun h => le_of_tendsto' (k h) fun _ => rkAt_le_card ..⟩⟩]
    refine ⟨c, lim, fun s p => Tendsto.mono_left (tendsto_nhds.2 fun U o m => ?_) le⟩
    have : Tendsto (s * ·) l l := by
      obtain rfl | rfl := h
      exacts [by simpa using TendstoNhdsWithinIoi.const_mul p (tendsto_id (x := 𝓝[>] (0 : ℝ))), tendsto_id.const_mul_atTop p]
    simp only [← mul_assoc]
    exact ((lim.comp this).eventually (o.mem_nhds m)).mono fun h m => (k (s * h)).eventually (o.mem_nhds m)
  obtain ⟨Ω, _, _, red, g, s⟩ := exists_field t.snd (t.snd.eventually r |>.and (t.fst.eventually (show ∀ᶠ h in l, 0 < h by
    obtain rfl | rfl := h; exacts [self_mem_nhdsWithin, eventually_gt_atTop 0])) |>.mono fun _ h => ⟨h.1.1, mul_pos h.2 h.1.2⟩) fun f X => (lim f X).imp fun _ => And.right
  have k : IsReduction v a l red := fun _ _ _ _ f X _ => let ⟨_, t, s'⟩ := lim f X; tendsto_nhds_unique s'.tendsto (s f X).tendsto ▸ t
  exact ⟨Ω, inferInstance, inferInstance, red, k, fun s => ⟨(k.rich_const s).hasPackingsAndSwaps_of_le_of_le le_top (k.exchangeable_eq_top_of_generates s g).ge⟩, g⟩

end Maass.Remote
