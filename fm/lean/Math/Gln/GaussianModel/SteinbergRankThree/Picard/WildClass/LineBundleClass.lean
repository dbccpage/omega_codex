import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.VolumeLimit
import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Classes

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations Maass Hodge Hodge.Variety Descent Filter Topology

section

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [LorentzAxis E] {H x y : E} {l : Filter J} {a b : J → E}

theorem tendsto_dot (s : Tendsto a l (𝓝 x)) (t : Tendsto b l (𝓝 y)) : Tendsto (fun j => a j ⬝ b j) l (𝓝 (x ⬝ y)) :=
  ((continuous_fst.hodgeDot continuous_snd).tendsto (x, y)).comp (s.prodMk_nhds t)

theorem tendsto_zero_of_dot (t : Timelike H) (d : Tendsto (fun j => H ⬝ a j) l (𝓝 0)) (s : Tendsto (fun j => a j ⬝ a j) l (𝓝 0)) : Tendsto a l (𝓝 0) :=
  let ⟨C, _, h⟩ := t.exists_norm_le
  squeeze_zero_norm (fun j => Real.le_sqrt_of_sq_le (h (a j))) (by simpa using ((((d.pow 2).const_mul 2).sub (s.const_mul (H ⬝ H))).const_mul C).sqrt)

end

variable {G : HaarGroup} {k : G → ℝ}

namespace Pair

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P J : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) [v.Pointed] (A : Pair Ω G P)
  {c : ℝ} {l : Filter J} {α β : J → Profile G}

def half (s : ℤˣ) (u : G) (α : Profile G) : v.variety.Cl :=
  (2⁻¹ : ℝ) • (v.variety.cls (A.sys v 1 u α) + ((s : ℤ) : ℝ) • v.variety.cls (A.sys v (-1) u α))

namespace IsExact

variable {v A} (h : A.IsExact v c k)
include h

theorem tendsto_one (t : Tendsto α l (⊥ : Level G).thin) (u) (η : ℝ) (big : 1 < η := by norm_num) :
    letI a j s := η • v.H + v.variety.cls (A.sys v s u (α j))
    Tendsto (fun j => (∑ s, a j s ⬝ a j s) / 2) l (𝓝 ((η + c) ^ 2 - k 1)) := by
  simpa [expected] using h.tendsto_volume (ι := Unit) (η := η) (fun _ => t) (by simpa) 1 fun _ => u

theorem tendsto_degree (u) : Tendsto (v.H ⬝ A.half v 1 u ·) (⊥ : Level G).thin (𝓝 c) := by
  convert (((h.tendsto_one tendsto_id u 3).sub (h.tendsto_one tendsto_id u 2)).sub_const 5).div_const 2 using 2
  · simp [half, dot_comm (v.variety.cls _) v.H]; ring
  ring

variable (even : ∀ u, k u⁻¹ = k u)
include even

theorem tendsto_half (a : Tendsto α l (⊥ : Level G).thin) (b : Tendsto β l (⊥ : Level G).thin) (s u u') :
    Tendsto (fun j => A.half v s u (α j) ⬝ A.half v s u' (β j)) l (𝓝 (if s = 1 then c ^ 2 else -k (u * u'⁻¹))) := by
  have two s := (((h.tendsto_volume (α := ![α, β]) (η := 3) (Fin.forall_fin_two.2 ⟨a, b⟩) (by norm_num) ![1, s] ![u, u']).sub
    (h.tendsto_one a u 3)).sub (h.tendsto_one b u' 3)).add_const 9
  convert ((two 1).add ((two (-1)).const_mul ((s : ℤ) : ℝ))).div_const 4 using 2 with j
  · rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [half, dot_comm (v.variety.cls (A.sys v _ u' (β j))) (v.variety.cls (A.sys v _ u (α j)))] <;> ring
  have := even (u * u'⁻¹)
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [expected] at this ⊢ <;> linarith

theorem tendsto_mean (u) : Tendsto (A.half v 1 u) (⊥ : Level G).thin (𝓝 (c • v.H)) := by
  refine tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_dot v.tower.timelike_H (by simpa using (h.tendsto_degree u).sub_const c) ?_)
  convert ((h.tendsto_half even tendsto_id tendsto_id 1 u u).sub ((h.tendsto_degree u).const_mul (2 * c))).add_const (c ^ 2) using 2 <;>
    simp [dot_comm (A.half ..) v.H] <;> ring

theorem exists_tendsto (𝒰 : Ultrafilter (Profile G)) (t : 𝒰 ≤ (⊥ : Level G).thin) (u) : ∃ y, Tendsto (A.half v (-1) u) 𝒰 (𝓝 y) := by
  obtain ⟨d, -, lim : Tendsto _ _ _⟩ := (isCompact_Icc (a := -(c + 1)) (b := c + 1)).ultrafilter_le_nhds (𝒰.map (v.H ⬝ A.half v (-1) u ·)) <|
    le_principal_iff.2 <| t <| ((h.tendsto_degree u).eventually_le_const (lt_add_one c)).mono fun α le => by
      have n s := v.tower.nef_H.dot_nonneg (nef_cls (A.sys v s u α))
      simp [half] at le ⊢; constructor <;> linarith [n 1, n (-1)]
  refine cauchy_map_iff_exists_tendsto.1 ((IsUniformAddGroup.cauchy_map_iff_tendsto ..).2 ⟨inferInstance, tendsto_zero_of_dot v.tower.timelike_H ?_ ?_⟩)
  · simpa using (lim.comp tendsto_fst).sub (lim.comp tendsto_snd)
  have e {α β} (a : Tendsto α (𝒰 ×ˢ 𝒰 : Filter (Profile G × Profile G)) 𝒰) (b : Tendsto β _ 𝒰) :=
    h.tendsto_half even (a.mono_right t) (b.mono_right t) (-1) u u
  simpa using ((e tendsto_fst tendsto_fst).sub (e tendsto_snd tendsto_fst)).sub ((e tendsto_fst tendsto_snd).sub (e tendsto_snd tendsto_snd))

end IsExact

end Pair

theorem Exact.exists_class {A : Base G} (h : Exact A.v.toGround k) (even : ∀ u, k u⁻¹ = k u) :
    ∃ y, ∃ d : ℝ, A.IsTrue y ∧ ∀ u v, A.act u y ⬝ A.act v y = -(k (u * v⁻¹) + d ^ 2) := by
  obtain ⟨B, c, mem, const, e⟩ := h
  have h : B.IsExact A.v c k := ⟨mem, const, e⟩
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (⊥ : Level G).thin
  obtain ⟨y, t⟩ := h.exists_tendsto even 𝒰 le 1
  have mean := (h.tendsto_mean even 1).mono_left le
  have plus : Nef (c • A.H + y) := isClosed_nef.mem_of_tendsto (mean.add t) <| .of_forall fun α => by
    change Nef _; convert nef_cls (V := A.V) (B.sys A.v 1 1 α); simp only [Pair.half]; push_cast; module
  have minus : Nef (c • A.H - y) := isClosed_nef.mem_of_tendsto (mean.sub t) <| .of_forall fun α => by
    change Nef _; convert nef_cls (V := A.V) (B.sys A.v (-1) 1 α); simp only [Pair.half]; push_cast; module
  have thin u : Tendsto (Scaling.inner u).app 𝒰 (⊥ : Level G).thin := ((Scaling.inner u).tendsto_app ⊥).mono_left <| le.trans_eq <|
    congrArg _ (SetLike.ext fun g => (map_eq_one_iff _ (Scaling.inner u).aut.injective).symm)
  have move s u : ∀ᶠ α in 𝒰, A.act u (A.V.cls (B.sys A.v s 1 α)) = A.V.cls (B.sys A.v s u ((Scaling.inner u).app α)) := by
    filter_upwards [le (h.eventually_finite s 1)] with α f
    refine ((Surface.Var.Map.act A.v u).cl_cls _ f).trans (congrArg _ ?_)
    rw [Pair.sys, Sys.map_sys _ (A.v.tower.const_le (const s)) (A.v.tower.field_K mem Level.bot_fixes)]
    refine congrArg₂ _ (A.v.act_const u (const s)) ((A.v.act_K u mem _).trans ?_)
    rw [B.T.K_smul]; congr 1; ext; simp
  have act u : Tendsto (fun α => B.half A.v (-1) u ((Scaling.inner u).app α)) 𝒰 (𝓝 (A.act u y)) :=
    (((A.act u).continuous.tendsto _).comp t).congr' ((eventually_all.2 (move · u)).mono fun α e => by simp [Pair.half, e])
  have deg u : A.H ⬝ A.act u y = A.H ⬝ y := by rw [← Base.dot_act u A.H y, Base.act_H]
  refine ⟨y - (A.H ⬝ y) • A.H, A.H ⬝ y, ⟨by simp, c + |A.H ⬝ y|, ?_, ?_⟩, fun u v => ?_⟩
  · convert plus.add (A.v.tower.nef_H.smul (sub_nonneg.2 (le_abs_self (A.H ⬝ y)))) using 1; module
  · convert minus.add (A.v.tower.nef_H.smul (sub_nonneg.2 (neg_le_abs (A.H ⬝ y)))) using 1; module
  simp [dot_comm (A.act u y) A.H, deg, tendsto_nhds_unique (tendsto_dot (act u) (act v)) (h.tendsto_half even (thin u) (thin v) (-1) u v)]
  ring

end SteinbergRankThree.Picard.Wild
